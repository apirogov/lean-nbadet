/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Soundness.Core

/-!
# Heuristic soundness: rank and run analysis

The second half of the generic heuristic soundness proof: dense-rank stability,
run monotonicity, breakpoint reachability, and the accepting-run analysis.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic

open Set Cslib Automata
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- If a rank below `r` is present in `ranks` but absent from `ranks'`, and
    every `ranks'` element below `r` is also in `ranks`, then the dense count of
    `ranks'` below `r` is strictly smaller. -/
lemma rankShift_lt_of_mem_not_mem {ranks ranks' : List ℕ} {r k : ℕ}
    (hnod : ranks.Nodup) (hnod' : ranks'.Nodup)
    (hkr : k < r) (hk : k ∈ ranks) (hk' : k ∉ ranks')
    (hsub : ∀ x, x ∈ ranks' → x < r → x ∈ ranks) :
    rankShift ranks' r < rankShift ranks r := by
  unfold rankShift
  let p : ℕ → Bool := fun x => decide (x < r)
  have hfilt_sub : (ranks'.filter p).toFinset ⊆ (ranks.filter p).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    rw [List.mem_filter] at hx ⊢
    exact ⟨hsub x hx.1 (by simpa [p] using of_decide_eq_true hx.2), hx.2⟩
  have hk_old : k ∈ ranks.filter p := by
    rw [List.mem_filter]
    exact ⟨hk, by simp [p, hkr]⟩
  have hk_new : k ∉ ranks'.filter p := by
    rw [List.mem_filter]
    exact fun h => hk' h.1
  have hproper : (ranks'.filter p).toFinset ⊂ (ranks.filter p).toFinset := by
    refine ssubset_iff_subset_ne.mpr ⟨hfilt_sub, ?_⟩
    intro heq
    have : k ∈ (ranks'.filter p).toFinset := by
      rw [heq]
      exact List.mem_toFinset.mpr hk_old
    exact hk_new (List.mem_toFinset.mp this)
  have hcard := Finset.card_lt_card hproper
  rw [List.toFinset_card_of_nodup (hnod'.filter p),
    List.toFinset_card_of_nodup (hnod.filter p)] at hcard
  exact hcard


/-- The flattened ranks of all current component positions. -/
noncomputable def currentRanks (s : RawState Q σ) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.comps i).toPreSlice.map (·.r)).flatten

/-- Current component ranks are duplicate-free: ranks are injective inside each
    component and globally disjoint across components. -/
lemma currentRanks_nodup (s : RawState Q σ) :
    (currentRanks s).Nodup := by
  rw [currentRanks, List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact toPreSlice_ranks_nodup _
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.disjoint_left]
    intro r hr hs
    have hi' : i < σ.m := by simpa using hi
    have hj' : j < σ.m := by simpa using hj
    let ii : Fin σ.m := ⟨i, hi'⟩
    let jj : Fin σ.m := ⟨j, hj'⟩
    have hri : r ∈ ((s.comps ii).toPreSlice.map (·.r)) := by simpa [ii] using hr
    have hrj : r ∈ ((s.comps jj).toPreSlice.map (·.r)) := by simpa [jj] using hs
    obtain ⟨e, he, her⟩ := List.mem_map.mp hri
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he
    obtain ⟨e', he', her'⟩ := List.mem_map.mp hrj
    obtain ⟨k', hk', hek'⟩ := List.mem_iff_getElem.mp he'
    let ki : Fin (s.comps ii).arity := ⟨k, by simpa using hk⟩
    let kj : Fin (s.comps jj).arity := ⟨k', by simpa using hk'⟩
    have hkval : ((s.comps ii).rank ki).val = r := by
      rw [← her, ← hek, toPreSlice_getElem]
    have hkval' : ((s.comps jj).rank kj).val = r := by
      rw [← her', ← hek', toPreSlice_getElem]
    have hne : ii ≠ jj := by
      intro h
      have hvals : i = j := by simpa [ii, jj] using congrArg Fin.val h
      omega
    have heq : (s.comps ii).rank ki = (s.comps jj).rank kj :=
      Fin.ext (hkval.trans hkval'.symm)
    exact (Set.disjoint_left.mp (s.rank_disjoint ii jj hne) (Set.mem_range_self _))
      ⟨kj, heq.symm⟩



/-- Every current component rank is below the current pool size. -/
lemma currentRanks_lt_poolSize (s : RawState Q σ) {r : ℕ}
    (hr : r ∈ currentRanks s) : r < s.poolSize := by
  rw [currentRanks, List.mem_flatten] at hr
  obtain ⟨l, hl, hrl⟩ := hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨e, he, her⟩ := List.mem_map.mp hrl
  obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he
  rw [← her, ← hek, toPreSlice_getElem]
  exact (s.comps i).rank ⟨k, by simpa using hk⟩ |>.isLt
/-- The sum of tuple arities is the raw offset total. -/
lemma sum_arities_eq_rawOffsetNatOf {σ : ModularSetup Q} {poolSize : ℕ}
    (comps : Fin σ.m → MComponent Q poolSize) :
    ∀ n (hn : n ≤ σ.m),
      (∑ i : Fin n, (comps ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).arity)
        = rawOffsetNatOf comps n hn := by
  intro n
  induction n with
  | zero => intro hn; simp [rawOffsetNatOf]
  | succ n ih =>
    intro hn
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hn)]
    rfl

/-- The flattened current rank list has length equal to the raw total arity. -/
lemma currentRanks_length_eq_totalArity {σ : ModularSetup Q} (s : RawState Q σ) :
    (currentRanks s).length = s.totalArity := by
  rw [currentRanks, List.length_flatten]
  have hmap : (List.ofFn fun i : Fin σ.m => (s.comps i).toPreSlice.map (·.r)).map List.length
      = List.ofFn fun i : Fin σ.m => (s.comps i).arity := by
    rw [List.ofFn_eq_map, List.map_map]
    conv_rhs => rw [List.ofFn_eq_map]
    apply List.map_congr_left
    intro i _
    simp [MComponent.toPreSlice_length]
  rw [hmap, List.sum_ofFn]
  exact sum_arities_eq_rawOffsetNatOf (s.comps) σ.m le_rfl


/-- A family transition's pool size equals its total arity: both are the sum of
    the merged tuple lengths. -/
lemma finalStepFam_poolSize_eq_totalArity [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (s.finalStepFam p nba x dec σs).poolSize
      = (s.finalStepFam p nba x dec σs).totalArity := by
  have hpool : (s.finalStepFam p nba x dec σs).poolSize
      = ∑ i : Fin σ.m, (s.mergedFam p nba x dec σs i).length := by
    rw [show (s.finalStepFam p nba x dec σs).poolSize
        = (s.allRanksFam p nba x dec σs).length from rfl]
    rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq, List.length_flatten,
      List.map_ofFn, List.sum_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, List.length_map]
  have htot : (s.finalStepFam p nba x dec σs).totalArity
      = ∑ i : Fin σ.m, (s.mergedFam p nba x dec σs i).length := by
    rw [show (s.finalStepFam p nba x dec σs).totalArity
        = rawOffsetNatOf (fun i => s.finalCompCFam p nba x dec σs i) σ.m le_rfl
          from rfl]
    rw [← sum_arities_eq_rawOffsetNatOf (fun i => s.finalCompCFam p nba x dec σs i)
      σ.m le_rfl]
    rfl
  rw [hpool, htot]

/-- The family initial state's pool size equals its total arity. -/
lemma initFam_poolSize_eq_totalArity (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) :
    (RawState.initFam p.store nba σ).poolSize
      = (RawState.initFam p.store nba σ).totalArity := by
  have htot : (RawState.initFam p.store nba σ).totalArity
      = ∑ _i : Fin σ.m, 1 := by
    rw [show (RawState.initFam p.store nba σ).totalArity
        = rawOffsetNatOf (fun i => (RawState.initFam p.store nba σ).comps i)
            σ.m le_rfl from rfl]
    rw [← sum_arities_eq_rawOffsetNatOf
      (fun i => (RawState.initFam p.store nba σ).comps i) σ.m le_rfl]
    simp [RawState.initFam]
  rw [htot]
  simp [RawState.initFam]

/-- Along a family run the pool size equals the total arity at every step. -/
lemma runFam_poolSize_eq_totalArity [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ∀ n, (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).poolSize
      = (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).totalArity := by
  intro n
  induction n with
  | zero => exact initFam_poolSize_eq_totalArity p nba
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact finalStepFam_poolSize_eq_totalArity p nba _ (w n) dec σs

/-- Under the dense-pool invariant `poolSize = totalArity`, the flattened
    current ranks are exactly `0 … poolSize-1`, so `rankShift` fixes every
    rank below the pool size. -/
lemma currentRanks_rankShift_self (s : RawState Q σ)
    (hpool : s.poolSize = s.totalArity) {r : ℕ} (hr : r < s.poolSize) :
    rankShift (currentRanks s) r = r := by
  have hnod := currentRanks_nodup s
  have hcard : (currentRanks s).toFinset.card = s.poolSize := by
    rw [List.toFinset_card_of_nodup hnod, currentRanks_length_eq_totalArity, hpool]
  have hsub : (currentRanks s).toFinset ⊆ Finset.range s.poolSize := by
    intro x hx
    exact Finset.mem_range.mpr
      (currentRanks_lt_poolSize s (List.mem_toFinset.mp hx))
  have heq : (currentRanks s).toFinset = Finset.range s.poolSize := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, hcard]
  have hfilter : ((currentRanks s).filter (fun x => decide (x < r))).toFinset
      = Finset.range r := by
    rw [List.toFinset_filter, heq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hxr⟩
      exact of_decide_eq_true hxr
    · intro hx
      exact ⟨lt_trans hx hr, decide_eq_true hx⟩
  rw [rankShift, ← List.toFinset_card_of_nodup (hnod.filter _), hfilter, Finset.card_range]

/-- Under the dense-pool invariant, every rank below the pool size occurs in
    the flattened current ranks. -/
lemma currentRanks_dense (s : RawState Q σ)
    (hpool : s.poolSize = s.totalArity) :
    ∀ x < s.poolSize, x ∈ currentRanks s := by
  intro x hx
  have hnod := currentRanks_nodup s
  have hcard : (currentRanks s).toFinset.card = s.poolSize := by
    rw [List.toFinset_card_of_nodup hnod, currentRanks_length_eq_totalArity, hpool]
  have hsub : (currentRanks s).toFinset ⊆ Finset.range s.poolSize := by
    intro y hy
    exact Finset.mem_range.mpr
      (currentRanks_lt_poolSize s (List.mem_toFinset.mp hy))
  have heq : (currentRanks s).toFinset = Finset.range s.poolSize := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, hcard]
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hx)

/-- **Dense-rank counting excludes red ranks below a stable rank:** a rank
    `k < R` present in the current rank pool but absent from the next rank pool
    contradicts the density of both pools when `R` is below both pool sizes. -/
lemma no_red_below_of_dense (s s' : RawState Q σ)
    (hs : s.poolSize = s.totalArity) (hs' : s'.poolSize = s'.totalArity)
    {R k : ℕ} (hR : R < s.poolSize) (hR' : R < s'.poolSize)
    (hkR : k < R) (hk : k ∈ currentRanks s) (hk' : k ∉ currentRanks s') :
    False := by
  have hsub : ∀ x ∈ currentRanks s', x < R → x ∈ currentRanks s := by
    intro x _ hxR
    exact currentRanks_dense s hs x (lt_trans hxR hR)
  have hlt := rankShift_lt_of_mem_not_mem (currentRanks_nodup s)
    (currentRanks_nodup s') hkR hk hk' hsub
  rw [currentRanks_rankShift_self s hs hR,
    currentRanks_rankShift_self s' hs' hR'] at hlt
  exact lt_irrefl R hlt

/-- A natural occurring in a component's pre-slice ranks is one of its rank
    values. -/
lemma mem_rankSet_of_mem_ranks {poolSize : ℕ} {c : MComponent Q poolSize} {k : ℕ}
    (hk : k ∈ c.toPreSlice.map (·.r)) (hpool : k < poolSize) :
    (⟨k, hpool⟩ : Fin poolSize) ∈ c.rankSet := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hk
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  exact Set.mem_range.mpr ⟨j, Fin.ext her⟩

/-- A relocated rank below the old pool size is an old component rank: fresh
    step and relocation ranks always start at the old pool size. -/
lemma relocCompFam_rank_origin (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) {r : ℕ}
    (hsp : s.poolSize ≤ s.stepPool)
    (hr : r ∈ (s.relocCompFam p nba x i).toPreSlice.map (·.r))
    (hpool : r < s.poolSize) :
    r ∈ (s.comps i).toPreSlice.map (·.r) := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  have hreloc := (p.component.ruleOf i).relocateStore_rank_old_or_fresh
    (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
    (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega)
    (by
      rw [RawState.SnewFam]
      exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')) j
  rcases hreloc with hold | hfresh
  · obtain ⟨k, hk⟩ := hold
    have hkr : ((s.stepCompFam p nba x i).rank k).val = r := hk.trans her
    simp only [RawState.stepCompFam, RawState.stepCompOf] at hkr
    have hstep := (p.component.ruleOf i).step_rank_old_or_fresh nba
      (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) k
    rcases hstep with hold' | hfresh'
    · obtain ⟨l, hl⟩ := hold'
      have hlr : ((s.comps i).rank l).val = r := hl.trans hkr
      rw [← hlr]
      exact MComponent.mem_ranks_toPreSlice (s.comps i) l
    · obtain ⟨hb, _⟩ := hfresh'
      omega
  · have hr_eq : r = s.stepPool + i.val := by
      rw [← her]
      exact hfresh
    omega

/-- A pruned rank below the old pool size is an old component rank. -/
lemma pruneCompFam_rank_origin [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {r : ℕ}
    (hsp : s.poolSize ≤ s.stepPool)
    (hr : r ∈ (s.pruneCompFam p nba x dec i).slice.map (·.r))
    (hpool : r < s.poolSize) :
    r ∈ (s.comps i).toPreSlice.map (·.r) :=
  relocCompFam_rank_origin p nba s x i hsp
    (prune_slice_ranks_subset _ (dec := dec) r hr) hpool

/-- Red membership for the heuristic family reduces to a prune-red rank of one
    of its tuples (all three rules use the prune red set). -/
lemma heuristicRedFam [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ} :
    k ∈ s.redFam (heuristicFamily nba) nba x dec ↔
      ∃ i, k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red := by
  rw [RawState.redFam_eq]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rcases admissibleRuleCases nba i with h | h | ⟨hacc, h⟩
    · rw [h] at hi
      exact hi
    · rw [h] at hi
      exact hi
    · rw [h] at hi
      exact hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rcases admissibleRuleCases nba i with h | h | ⟨hacc, h⟩
    · rw [h]
      exact hi
    · rw [h]
      exact hi
    · rw [h]
      exact hi

/-- A red rank of a heuristic-family step disappears from the next raw merged
    rank pool: merged ranks come from pruned ranks, and relocated rank pools of
    distinct tuples are disjoint. -/
lemma heuristicRedFam_not_mem_allRanks [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {k : ℕ}
    (hred : k ∈ s.redFam (heuristicFamily nba) nba x dec) :
    k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  obtain ⟨i, hi⟩ := (heuristicRedFam nba s x dec).mp hred
  have hreloc_i : k ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) :=
    prune_red_mem_input_ranks (ps := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) hi
  have hnot_i : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    ((red_iff _ k).mp hi).2
  have hklt_i : k < s.stepPool + (extSetup nba).m := by
    obtain ⟨e, he, her⟩ := List.mem_map.mp hreloc_i
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have hval : ((s.relocCompFam (heuristicFamily nba) nba x i).rank j).val = k := her
    have := ((s.relocCompFam (heuristicFamily nba) nba x i).rank j).isLt
    omega
  intro hk
  rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq, List.mem_flatten] at hk
  obtain ⟨l, hl, hkl⟩ := hk
  obtain ⟨i', rfl⟩ := List.mem_ofFn.mp hl
  have hpr : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i').slice.map (·.r) :=
    RawState.mergedRanksSubsetFam s (heuristicFamily nba) nba x dec σs i' k hkl
  have hreloc_i' : k ∈ (s.relocCompFam (heuristicFamily nba) nba x i').toPreSlice.map (·.r) :=
    prune_slice_ranks_subset _ (dec := dec) k hpr
  have hklt_i' : k < s.stepPool + (extSetup nba).m := by
    obtain ⟨e, he, her⟩ := List.mem_map.mp hreloc_i'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have hval : ((s.relocCompFam (heuristicFamily nba) nba x i').rank j).val = k := her
    have := ((s.relocCompFam (heuristicFamily nba) nba x i').rank j).isLt
    omega
  have hii : i' = i := by
    by_contra hne
    have hdisj := RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba s x
      (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba s x
        (fun i j hij => s.rank_disjoint i j hij)) i' i hne
    exact (Set.disjoint_left.mp hdisj
      (mem_rankSet_of_mem_ranks hreloc_i' hklt_i'))
      (mem_rankSet_of_mem_ranks hreloc_i hklt_i)
  exact hnot_i (hii ▸ hpr)

/-- A nodup natural list whose dense rank count at `R` is `R` contains every
    value below `R`. -/
lemma mem_lt_of_rankShift_self {l : List ℕ} (hnod : l.Nodup) {R : ℕ}
    (hR : rankShift l R = R) :
    ∀ k < R, k ∈ l := by
  have hnodf : (l.filter (fun x => decide (x < R))).Nodup := hnod.filter _
  have hcard : (l.filter (fun x => decide (x < R))).toFinset.card = R := by
    rw [List.toFinset_card_of_nodup hnodf]
    exact hR
  have hsub : (l.filter (fun x => decide (x < R))).toFinset ⊆ Finset.range R := by
    intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    exact Finset.mem_range.mpr (of_decide_eq_true hx.2)
  have heq : (l.filter (fun x => decide (x < R))).toFinset = Finset.range R := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, hcard]
  intro k hk
  have hmem : k ∈ (l.filter (fun x => decide (x < R))).toFinset := by
    rw [heq]
    exact Finset.mem_range.mpr hk
  exact (List.mem_filter.mp (List.mem_toFinset.mp hmem)).1

/-- **Stable tracked rank forces the survivor rank:** if the tracked position's
    rank equals `R` both before and after a deterministic step, then the pruned
    survivor carrying the tracked successor has rank exactly `R`. -/
lemma detStablePruneRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {u u' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hpos : u ∈ (s.comps j).sets pos) (htr : nba.Tr u x u')
    (hprt : u' ∈ (extSetup nba).prt j)
    (R : ℕ) (hR : ((s.comps j).rank pos).val = R)
    (pos' : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity)
    (hpos' : u' ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).sets pos')
    (hR' : (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).rank pos').val = R) :
    ∃ (l : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.length)),
      u' ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.get l).s ∧
      ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.get l).r = R := by
  obtain ⟨l, hlmem, hlq⟩ :=
    detPruneRankLeOfRule (heuristicFamily nba) nba s x j hrule dec pos hmono hpos htr hprt
  obtain ⟨m, hmmem, hmq⟩ :=
    detMergedLeOfPrunedOfFamily (heuristicFamily nba) nba s x j dec σs
      (List.get_mem _ l) hlmem
  let m' : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity :=
    ⟨m.val, by
      change m.val < (s.mergedFam (heuristicFamily nba) nba x dec σs j).length
      exact m.isLt⟩
  have hmem' : u' ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).sets m' := by
    simp only [RawState.finalStepFam, RawState.finalCompCFam]
    exact hmmem
  have hm'eq : m' = pos' := by
    by_contra hne
    have hdisj := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).disjoint m' pos' hne
    exact (Set.disjoint_left.mp hdisj hmem') hpos'
  have hrankEq : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r = R := by
    rw [← hR', ← hm'eq]
    rfl
  have hnod := RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs
  have hshift_le : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r
        ≤ ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r :=
    rankShift_le_self_of_nodup hnod _
  have hqle : ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.get l).r ≤ R := by
    rw [← hR]
    exact hlq
  have hmle : ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r ≤ R :=
    le_trans hmq hqle
  have hy : ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r = R := by
    omega
  have hq : ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.get l).r = R := by
    omega
  exact ⟨l, hlmem, hq⟩

/-- **Stable tracked rank yields raw rank density:** under the hypotheses of
    `detStablePruneRank`, every rank at most `R` occurs in the step's raw merged
    rank pool. -/
lemma detStableAllRanks [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {u u' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hpos : u ∈ (s.comps j).sets pos) (htr : nba.Tr u x u')
    (hprt : u' ∈ (extSetup nba).prt j)
    (R : ℕ) (hR : ((s.comps j).rank pos).val = R)
    (pos' : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity)
    (hpos' : u' ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).sets pos')
    (hR' : (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).rank pos').val = R) :
    ∀ k ≤ R, k ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  obtain ⟨l, hlmem, hlR⟩ :=
    detStablePruneRank nba s x j hrule dec σs pos hmono hpos htr hprt R hR pos' hpos' hR'
  obtain ⟨m, hmmem, hmq⟩ :=
    detMergedLeOfPrunedOfFamily (heuristicFamily nba) nba s x j dec σs
      (List.get_mem _ l) hlmem
  let m' : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity :=
    ⟨m.val, by
      change m.val < (s.mergedFam (heuristicFamily nba) nba x dec σs j).length
      exact m.isLt⟩
  have hmem' : u' ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).sets m' := by
    simp only [RawState.finalStepFam, RawState.finalCompCFam]
    exact hmmem
  have hm'eq : m' = pos' := by
    by_contra hne
    have hdisj := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).disjoint m' pos' hne
    exact (Set.disjoint_left.mp hdisj hmem') hpos'
  have hrankEq : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r = R := by
    rw [← hR', ← hm'eq]
    rfl
  have hmle : ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r ≤ R := by
    exact hmq.trans (by rw [hlR])
  have hnod := RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs
  have hshift_le : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r
        ≤ ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r :=
    rankShift_le_self_of_nodup hnod _
  have hy : ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r = R := by
    omega
  have hRshift : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) R = R := by
    rw [← hy]
    rw [← hy] at hrankEq
    exact hrankEq
  have hRmem : R ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
    rw [← hy]
    exact RawState.memAllRanksGetFam s (heuristicFamily nba) nba x dec σs j m
  have hdense := mem_lt_of_rankShift_self hnod hRshift
  intro k hk
  rcases lt_or_eq_of_le hk with hklt | rfl
  · exact hdense k hklt
  · exact hRmem


/-- Along a family run, the current pool never exceeds the step pool. -/
lemma runFam_poolSize_le_stepPool {σ : ModularSetup Q} [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n, (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).poolSize
      ≤ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).stepPool := by
  intro n
  induction n with
  | zero =>
    simp [RawState.initFam]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact Nat.le_add_right _ _


/-- The heuristic family's run started from its canonical initial state. -/
noncomputable def heuristicRun [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) : ℕ → RawState Q (extSetup nba) :=
  fun n => RawState.runFam (heuristicFamily nba) nba dec σs
    (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n

@[simp] lemma heuristicRun_zero [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    heuristicRun nba dec σs w 0
      = RawState.initFam (heuristicFamily nba).store nba (extSetup nba) := rfl

@[simp] lemma heuristicRun_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    heuristicRun nba dec σs w (n + 1)
      = (heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
          nba (w n) dec σs := rfl

/-- **Deterministic red-event elimination:** once the tracked deterministic
    rank is constant, every red rank of the global family at a step is strictly
    above that rank.  Red ranks vanish from the next raw rank pool, while the
    stable tracked rank forces all raw ranks up to it to be present. -/
lemma detRunRedRankGtOfStable [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    {N : ℕ} (hN : ∀ n ≥ N, r (n + 1) = r n)
    {n : ℕ} (hn : N ≤ n) {k : ℕ}
    (hred : k ∈ (heuristicRun nba dec σs w n).redFam (heuristicFamily nba) nba (w n) dec) :
    r n < k := by
  by_contra hle
  have hkR : k ≤ r n := by omega
  have hex : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
      u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k :=
    fun n => (MComponent.mem_Qt (c := (heuristicRun nba dec σs w n).comps j)).mp (htrack n)
  let posOf : ∀ n, Fin ((heuristicRun nba dec σs w n).comps j).arity :=
    fun n => Classical.choose (hex n)
  have hposOf : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).sets (posOf n) :=
    fun n => Classical.choose_spec (hex n)
  have hrpos : ∀ n, r n = (((heuristicRun nba dec σs w n).comps j).rank (posOf n)).val := by
    intro n
    obtain ⟨k, hk, hrk⟩ := hr n
    have hkpos : k = posOf n := by
      by_contra hne
      have hdisj := ((heuristicRun nba dec σs w n).comps j).disjoint k (posOf n) hne
      exact (Set.disjoint_left.mp hdisj hk) (hposOf n)
    rw [hrk, hkpos]
  have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
    have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
    simpa [heuristicRun] using this
  have hR : (((heuristicRun nba dec σs w n).comps j).rank (posOf n)).val = r n :=
    (hrpos n).symm
  have hR' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank
      (posOf (n + 1))).val = r n := by
    rw [← hrpos (n + 1), hN n hn]
  have hall := detStableAllRanks nba (heuristicRun nba dec σs w n) (w n) j hrule dec σs
    (posOf n) hmono (hposOf n) (hrun n) (hprt (n + 1)) (r n) hR
    (posOf (n + 1)) (by simpa [heuristicRun] using hposOf (n + 1)) hR'
  exact heuristicRedFam_not_mem_allRanks nba (heuristicRun nba dec σs w n) (w n) dec σs
    hred (hall k hkR)

/-- **Stable deterministic green witness:** once the tracked deterministic rank
    is constant, an accepting tracked successor makes that rank a green event of
    the global family at the step. -/
lemma detRunGreenMemOfSuccAccept [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    {N : ℕ} (hN : ∀ n ≥ N, r (n + 1) = r n)
    {n : ℕ} (hn : N ≤ n) (hacc : u (n + 1) ∈ nba.accept) :
    r n ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  have hex : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
      u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k :=
    fun n => (MComponent.mem_Qt (c := (heuristicRun nba dec σs w n).comps j)).mp (htrack n)
  let posOf : ∀ n, Fin ((heuristicRun nba dec σs w n).comps j).arity :=
    fun n => Classical.choose (hex n)
  have hposOf : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).sets (posOf n) :=
    fun n => Classical.choose_spec (hex n)
  have hrpos : ∀ n, r n = (((heuristicRun nba dec σs w n).comps j).rank (posOf n)).val := by
    intro n
    obtain ⟨k, hk, hrk⟩ := hr n
    have hkpos : k = posOf n := by
      by_contra hne
      have hdisj := ((heuristicRun nba dec σs w n).comps j).disjoint k (posOf n) hne
      exact (Set.disjoint_left.mp hdisj hk) (hposOf n)
    rw [hrk, hkpos]
  have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
    have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
    simpa [heuristicRun] using this
  have hR : (((heuristicRun nba dec σs w n).comps j).rank (posOf n)).val = r n :=
    (hrpos n).symm
  have hR' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank
      (posOf (n + 1))).val = r n := by
    rw [← hrpos (n + 1), hN n hn]
  obtain ⟨l, hlmem, hlR⟩ := detStablePruneRank nba (heuristicRun nba dec σs w n) (w n)
    j hrule dec σs (posOf n) hmono (hposOf n) (hrun n) (hprt (n + 1)) (r n) hR
    (posOf (n + 1)) (by simpa [heuristicRun] using hposOf (n + 1)) hR'
  rw [RawState.greenFam_eq]
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  rw [hrule]
  simp only [deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨((heuristicRun nba dec σs w n).pruneCompFam (heuristicFamily nba) nba (w n)
    dec j).slice.get l, List.get_mem _ l, hlR, u (n + 1), hlmem, hacc⟩

/-- A dominating rank below the empty-event sentinel is a genuine event. -/
lemma mKFam_mem_events_of_le [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {R : ℕ}
    (hle : s.mKFam p nba x dec ≤ R)
    (hR : R < s.stepPool + σ.m + 1) :
    s.mKFam p nba x dec ∈ s.eventsFam p nba x dec := by
  classical
  unfold RawState.mKFam at hle ⊢
  by_cases hne : (s.eventsFam p nba x dec).Nonempty
  · rw [dite_eq_left hne]
    exact Nat.sInf_mem hne
  · rw [dite_eq_right hne] at hle
    omega

/-- **Deterministic event-green condition:** if an accepting run is tracked in a
    deterministic tuple and its attached rank is eventually constant, then the
    minimal infinitely-often dominating rank is green whenever it occurs. -/
lemma detEventGreenOfStable [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    {N : ℕ} (hN : ∀ n ≥ N, r (n + 1) = r n)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  let R : ℕ := r N
  have hrconst : ∀ n ≥ N, r n = R := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hN n hn, ih]
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      R ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro M
    obtain ⟨m, hmM, hacc⟩ := hinf (max M N + 1)
    refine ⟨m - 1, by omega, ?_⟩
    have hstep : m - 1 + 1 = m := by omega
    rw [← hstep] at hacc
    have hnN : N ≤ m - 1 := by omega
    have h := detRunGreenMemOfSuccAccept nba dec σs w j hrule htrack hrun hprt hr hN hnN hacc
    rwa [hrconst (m - 1) hnN] at h
  have hRfreq : ∃ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec ≤ R :=
    hgreenfreq.mono fun n hn =>
      RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec (Set.mem_union_left _ hn)
  have hkR : k ≤ R := by
    by_contra hlt
    have hlt' : R < k := by omega
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hdom
    rw [Filter.frequently_atTop] at hRfreq
    obtain ⟨n, hnM, hle⟩ := hRfreq (max M N)
    have hdomn : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec :=
      hM n (le_trans (le_max_left _ _) hnM)
    omega
  refine Filter.eventually_atTop.2 ⟨N, fun n hn hmk => ?_⟩
  have hrn : r n = R := hrconst n hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n
  have hRpool : R < (heuristicRun nba dec σs w n).poolSize := by
    rw [← hrn, hrpos]
    exact (((heuristicRun nba dec σs w n).comps j).rank pos).isLt
  have hstep_le : (heuristicRun nba dec σs w n).poolSize
      ≤ (heuristicRun nba dec σs w n).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w n
  have hRlt : R < (heuristicRun nba dec σs w n).stepPool + (extSetup nba).m + 1 := by
    omega
  have hmemKF : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec :=
    mKFam_mem_events_of_le (heuristicFamily nba) nba (heuristicRun nba dec σs w n) (w n) dec
      (by rw [hmk]; exact hkR) hRlt
  rw [hmk] at hmemKF
  rw [RawState.eventsFam_eq, Set.mem_union] at hmemKF
  rcases hmemKF with hg | hrred
  · exact hg
  · have := detRunRedRankGtOfStable nba dec σs w j hrule htrack hrun hprt hr hN hn hrred
    omega

/-- **Deterministic event-green from tracking alone:** a tracked accepting run
    in a deterministic tuple satisfies the event-green condition for any rank
    that is eventually a lower bound of the dominating rank. -/
lemma detEventGreenOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  obtain ⟨r, N, hr, hN⟩ :=
    detRunRankEventuallyConstantOfRule (heuristicFamily nba) nba dec σs w j hrule htrack hrun hprt
  exact detEventGreenOfStable nba dec σs w j hrule htrack hrun hinf hprt
    (by simpa [heuristicRun] using hr) hN hdom

/-- A sequence that is non-increasing from `N` on is eventually constant. -/
lemma eventually_constant_of_nonincreasing_from {r : ℕ → ℕ} {N : ℕ}
    (h : ∀ n ≥ N, r (n + 1) ≤ r n) :
    ∃ M ≥ N, ∀ n ≥ M, r (n + 1) = r n := by
  let r' : ℕ → ℕ := fun m => r (N + m)
  have h' : ∀ m, r' (m + 1) ≤ r' m := by
    intro m
    have e1 : N + (m + 1) = m + N + 1 := by omega
    have e2 : N + m = m + N := by omega
    simpa [r', e1, e2] using h (m + N) (by omega)
  obtain ⟨M, hM⟩ := eventually_constant_of_nonincreasing r' h'
  refine ⟨M + N, by omega, ?_⟩
  intro n hn
  have h1 : r' ((n - N) + 1) = r' (n - N) := hM (n - N) (by omega)
  have h2 : N + ((n - N) + 1) = n + 1 := by omega
  have h3 : N + (n - N) = n := by omega
  simpa [r', h2, h3] using h1

/-- **From-`N` deterministic rank chain:** if the tracked run is known to stay
    in the tuple only from `N` on, the attached rank is still non-increasing
    from `N` on. -/
lemma detRunRankNonincreaseFromOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    ∃ r : ℕ → ℕ,
      (∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val) ∧
      ∀ n ≥ N, r (n + 1) ≤ r n := by
  have hex : ∀ n, N ≤ n → ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
      u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k :=
    fun n hn => (MComponent.mem_Qt (c := (heuristicRun nba dec σs w n).comps j)).mp (htrack n hn)
  let posOf : ∀ n, N ≤ n → Fin ((heuristicRun nba dec σs w n).comps j).arity :=
    fun n hn => Classical.choose (hex n hn)
  have hposOf : ∀ n (hn : N ≤ n),
      u n ∈ ((heuristicRun nba dec σs w n).comps j).sets (posOf n hn) :=
    fun n hn => Classical.choose_spec (hex n hn)
  let r : ℕ → ℕ := fun n =>
    if hn : N ≤ n then (((heuristicRun nba dec σs w n).comps j).rank (posOf n hn)).val else 0
  have hr : ∀ n (hn : N ≤ n),
      r n = (((heuristicRun nba dec σs w n).comps j).rank (posOf n hn)).val := by
    intro n hn
    simp only [r, dite_eq_left hn]
  refine ⟨r, ?_, ?_⟩
  · intro n hn
    exact ⟨posOf n hn, hposOf n hn, hr n hn⟩
  · intro n hn
    have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
      have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
      simpa [heuristicRun] using this
    obtain ⟨m, hmem, hrank⟩ :=
      detFinalStepTrackedRankLeOfRule (heuristicFamily nba) nba (heuristicRun nba dec σs w n)
        (w n) j hrule dec σs (posOf n hn) hmono (hposOf n hn) (hrun n) (hprt (n + 1) (by omega))
    have hmeq : m = posOf (n + 1) (by omega) := by
      by_contra hne
      have hdisj := ((heuristicRun nba dec σs w (n + 1)).comps j).disjoint m
        (posOf (n + 1) (by omega)) hne
      exact (Set.disjoint_left.mp hdisj hmem) (hposOf (n + 1) (by omega))
    rw [hr (n + 1) (by omega), hr n hn]
    simpa [hmeq, heuristicRun] using hrank

/-- **From-`N` rank stabilization:** a tracked deterministic run has an
    eventually constant attached rank on its tracked tail. -/
lemma detRunRankEventuallyConstantFromOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    ∃ r : ℕ → ℕ, ∃ N' ≥ N,
      (∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val) ∧
      ∀ n ≥ N', r (n + 1) = r n := by
  obtain ⟨r, hr, hmono⟩ :=
    detRunRankNonincreaseFromOfRule nba dec σs w j hrule N htrack hrun hprt
  obtain ⟨N', hN', hconst⟩ := eventually_constant_of_nonincreasing_from hmono
  exact ⟨r, N', hN', hr, hconst⟩

/-- **From-`N` red-event elimination:** on the tracked tail of a deterministic
    tuple, every red rank is strictly above the stable tracked rank. -/
lemma detRunRedRankGtFromOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ) {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {n : ℕ} (hn : M ≤ n) {k : ℕ}
    (hred : k ∈ (heuristicRun nba dec σs w n).redFam (heuristicFamily nba) nba (w n) dec) :
    r n < k := by
  by_contra hle
  have hkR : k ≤ r n := by omega
  have hnN : N ≤ n := le_trans hM hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n hnN
  obtain ⟨pos', hpos', hrpos'⟩ := hr (n + 1) (by omega)
  have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
    have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
    simpa [heuristicRun] using this
  have hR : (((heuristicRun nba dec σs w n).comps j).rank pos).val = r n := hrpos.symm
  have hR' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank pos').val = r n := by
    rw [← hrpos', hconst n hn]
  have hall := detStableAllRanks nba (heuristicRun nba dec σs w n) (w n) j hrule dec σs
    pos hmono hpos (hrun n) (hprt (n + 1) (by omega)) (r n) hR pos' hpos' hR'
  exact heuristicRedFam_not_mem_allRanks nba (heuristicRun nba dec σs w n) (w n) dec σs
    hred (hall k hkR)

/-- **From-`N` green witness:** on the tracked tail of a deterministic tuple, an
    accepting tracked successor makes the stable rank a green event. -/
lemma detRunGreenMemFromOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ) {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {n : ℕ} (hn : M ≤ n) (hacc : u (n + 1) ∈ nba.accept) :
    r n ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  have hnN : N ≤ n := le_trans hM hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n hnN
  obtain ⟨pos', hpos', hrpos'⟩ := hr (n + 1) (by omega)
  have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
    have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
    simpa [heuristicRun] using this
  have hR : (((heuristicRun nba dec σs w n).comps j).rank pos).val = r n := hrpos.symm
  have hR' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank pos').val = r n := by
    rw [← hrpos', hconst n hn]
  obtain ⟨l, hlmem, hlR⟩ := detStablePruneRank nba (heuristicRun nba dec σs w n) (w n)
    j hrule dec σs pos hmono hpos (hrun n) (hprt (n + 1) (by omega)) (r n) hR pos' hpos' hR'
  rw [RawState.greenFam_eq]
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  rw [hrule]
  simp only [deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨((heuristicRun nba dec σs w n).pruneCompFam (heuristicFamily nba) nba (w n)
    dec j).slice.get l, List.get_mem _ l, hlR, u (n + 1), hlmem, hacc⟩

/-- **From-`N` deterministic event-green condition:** the stable rank of a
    tracked accepting run in a deterministic tuple gives the event-green
    condition for the global minimal dominating rank. -/
lemma detEventGreenFromOfStable [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ) {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  let R : ℕ := r M
  have hrconst : ∀ n ≥ M, r n = R := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hconst n hn, ih]
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      R ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro M'
    obtain ⟨m, hmM, hacc⟩ := hinf (max M M' + 1)
    refine ⟨m - 1, by omega, ?_⟩
    have hstep : m - 1 + 1 = m := by omega
    rw [← hstep] at hacc
    have hnM : M ≤ m - 1 := by omega
    have h := detRunGreenMemFromOfRule nba dec σs w j hrule N hr hrun hprt hM hconst hnM hacc
    rwa [hrconst (m - 1) hnM] at h
  have hRfreq : ∃ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec ≤ R :=
    hgreenfreq.mono fun n hn =>
      RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec (Set.mem_union_left _ hn)
  have hkR : k ≤ R := by
    by_contra hlt
    have hlt' : R < k := by omega
    obtain ⟨M', hM'⟩ := Filter.eventually_atTop.mp hdom
    rw [Filter.frequently_atTop] at hRfreq
    obtain ⟨n, hnM', hle⟩ := hRfreq (max M' M)
    have hdomn : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec :=
      hM' n (le_trans (le_max_left _ _) hnM')
    omega
  refine Filter.eventually_atTop.2 ⟨M, fun n hn hmk => ?_⟩
  have hrn : r n = R := hrconst n hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n (le_trans hM hn)
  have hRpool : R < (heuristicRun nba dec σs w n).poolSize := by
    rw [← hrn, hrpos]
    exact (((heuristicRun nba dec σs w n).comps j).rank pos).isLt
  have hstep_le : (heuristicRun nba dec σs w n).poolSize
      ≤ (heuristicRun nba dec σs w n).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w n
  have hRlt : R < (heuristicRun nba dec σs w n).stepPool + (extSetup nba).m + 1 := by
    omega
  have hmemKF : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec :=
    mKFam_mem_events_of_le (heuristicFamily nba) nba (heuristicRun nba dec σs w n) (w n) dec
      (by rw [hmk]; exact hkR) hRlt
  rw [hmk] at hmemKF
  rw [RawState.eventsFam_eq, Set.mem_union] at hmemKF
  rcases hmemKF with hg | hrred
  · exact hg
  · have := detRunRedRankGtFromOfRule nba dec σs w j hrule N hr hrun hprt hM hconst hn hrred
    omega

/-- **From-`N` deterministic event-green from tracking alone.** -/
lemma detEventGreenFromOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  obtain ⟨r, M, hM, hr, hconst⟩ :=
    detRunRankEventuallyConstantFromOfRule nba dec σs w j hrule N htrack hrun hprt
  exact detEventGreenFromOfStable nba dec σs w j hrule N hr hrun hinf hprt hM hconst hdom

/-- **Deterministic terminal-regime reduction:** an accepting run tracked from
    `N` in a deterministic tuple yields `TailSoundFam` for the heuristic family. -/
lemma detTailSoundFamOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    TailSoundFam (heuristicFamily nba) nba dec σs w j N := by
  obtain ⟨k, _hkbound, hdom, hhits⟩ := heuristicExistsMKFamEvent nba dec σs w
  exact heuristicTailSoundFamOfEventGreen nba dec σs w j N hstart hrun hinf htrack k hdom hhits
    (detEventGreenFromOfTracked nba dec σs w j hrule N htrack hrun hinf hprt hdom)


/-- **Breakpoint rank stabilization:** the (singleton) rank of a tracked
    arity-one breakpoint tuple is eventually constant. -/
lemma heuristicBreakpointRankStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps j).Qt) (h0le : (s0.comps j).arity ≤ 1)
    (hA : ∀ n, u n ∈ nba.accept) (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ r : ℕ → ℕ,
      (∀ n, heuristicBreakpointProfileFrom nba dec σs s0 w j
        (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
          (fun n _ => hprt n) hrun m (Nat.zero_le m)) n = [r n]) ∧
      ∃ i₀, ∀ n ≥ i₀, r (n + 1) = r n := by
  let S : ℕ → RawState Q (extSetup nba) := fun n =>
    RawState.runFam (heuristicFamily nba) nba dec σs s0 w n
  have hu : ∀ n, u n ∈ ((S n).comps j).Qt := fun n =>
    heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0 (fun m _ => hprt m) hrun n
      (Nat.zero_le n)
  have h1 : ∀ n, ((S n).comps j).arity = 1 := by
    intro n
    have hle : ∀ m, ((S m).comps j).arity ≤ 1 := by
      intro m
      induction m with
      | zero => simpa [S] using h0le
      | succ m ih =>
        rw [show S (m + 1) = (S m).finalStepFam (heuristicFamily nba) nba (w m) dec σs
          from rfl]
        exact heuristicBreakpointFinalStepArityLeOne nba (S m) (w m) j hbrk hprt_acc dec σs ih
    have hpos : 0 < ((S n).comps j).arity :=
      MComponent.arity_pos_of_Qt_nonempty (c := (S n).comps j) ⟨u n, hu n⟩
    exact le_antisymm (hle n) hpos
  let rAt : ℕ → ℕ := fun n =>
    (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val
  have hprof : ∀ n, heuristicBreakpointProfileFrom nba dec σs s0 w j hu n = [rAt n] := by
    intro n
    exact heuristicBreakpointProfileEqSingleton nba dec σs s0 w j hu h1 n
  obtain ⟨i₀, hstab⟩ :=
    heuristicBreakpointProfileStabilizes nba dec σs s0 w j hbrk hprt_acc h0 h0le hA hprt hrun 0
  refine ⟨rAt, hprof, i₀, ?_⟩
  intro n hn
  have h := hstab n hn
  unfold Soundness.profileEqk at h
  rw [hprof n, hprof (n + 1), Soundness.kcut_singleton,
    Soundness.kcut_singleton] at h
  exact ((List.cons.inj h).1).symm

/-- **From-`N` breakpoint rank chain:** the singleton rank of a tracked
    breakpoint tuple is non-increasing from `N` on and eventually constant. -/
lemma heuristicBreakpointRankFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    ∃ r : ℕ → ℕ, ∃ M ≥ N,
      (∀ n ≥ N, ∃ h : 0 < ((heuristicRun nba dec σs w n).comps j).arity,
        ((heuristicRun nba dec σs w n).comps j).arity = 1 ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank ⟨0, h⟩).val) ∧
      ∀ n ≥ M, r (n + 1) = r n := by
  have hle : ∀ n, ((heuristicRun nba dec σs w n).comps j).arity ≤ 1 :=
    heuristicBreakpointRunArityLeOne nba dec σs w j hbrk hprt_acc
  have h1 : ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps j).arity = 1 := by
    intro n hn
    have hpos : 0 < ((heuristicRun nba dec σs w n).comps j).arity :=
      MComponent.arity_pos_of_Qt_nonempty (c := (heuristicRun nba dec σs w n).comps j)
        ⟨u n, htrack n hn⟩
    exact le_antisymm (hle n) hpos
  let r : ℕ → ℕ := fun n =>
    if hn : N ≤ n then
      (((heuristicRun nba dec σs w n).comps j).rank
        ⟨0, by have := h1 n hn; omega⟩).val
    else 0
  have hr : ∀ n (hn : N ≤ n), r n
      = (((heuristicRun nba dec σs w n).comps j).rank
          ⟨0, by have := h1 n hn; omega⟩).val := by
    intro n hn
    simp only [r, dite_eq_left hn]
  have hnoninc : ∀ n ≥ N, r (n + 1) ≤ r n := by
    intro n hn
    have hn1 : N ≤ n + 1 := by omega
    rw [hr (n + 1) hn1, hr n hn]
    have h1n : ((heuristicRun nba dec σs w n).comps j).arity = 1 := h1 n hn
    have hq : u n ∈ ((heuristicRun nba dec σs w n).comps j).sets
        ⟨0, by have := h1n; omega⟩ := by
      have := weak_mem_sets_zero_of_arity_one (c := (heuristicRun nba dec σs w n).comps j)
        h1n (htrack n hn)
      simpa using this
    obtain ⟨har', hval⟩ :=
      heuristicBreakpointFinalHeadRank nba (heuristicRun nba dec σs w n) (w n) j hbrk
        hprt_acc h1n hq (hrun n) (hprt_acc (hprt (n + 1) (by omega)))
        (hprt (n + 1) (by omega)) dec σs
    have hnod := RawState.allRanksFam_nodup (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec σs
    have hshift : rankShift ((heuristicRun nba dec σs w n).allRanksFam
        (heuristicFamily nba) nba (w n) dec σs)
        (((heuristicRun nba dec σs w n).comps j).rank
          ⟨0, by have := h1n; omega⟩).val
        ≤ (((heuristicRun nba dec σs w n).comps j).rank
          ⟨0, by have := h1n; omega⟩).val :=
      rankShift_le_self_of_nodup hnod _
    have hval' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank
        ⟨0, by have := h1 (n + 1) hn1; omega⟩).val
        = rankShift ((heuristicRun nba dec σs w n).allRanksFam
            (heuristicFamily nba) nba (w n) dec σs)
          (((heuristicRun nba dec σs w n).comps j).rank
            ⟨0, by have := h1n; omega⟩).val := by
      simpa [heuristicRun] using hval
    rw [hval']
    exact hshift
  obtain ⟨M, hM, hconst⟩ := eventually_constant_of_nonincreasing_from hnoninc
  refine ⟨r, M, hM, ?_, hconst⟩
  intro n hn
  exact ⟨by have := h1 n hn; omega, h1 n hn, hr n hn⟩

/-- A tracked breakpoint tuple whose singleton rank is `r n` has that rank as a
    green event at an accepting tracked successor. -/
lemma heuristicBreakpointGreenMem [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (n : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (h1n : ((heuristicRun nba dec σs w n).comps j).arity = 1)
    {r : ℕ → ℕ}
    (hrn : r n = (((heuristicRun nba dec σs w n).comps j).rank
      ⟨0, by have := h1n; omega⟩).val)
    (hq : u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (htr : nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : u (n + 1) ∈ (extSetup nba).prt j) :
    r n ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  have hq0 : u n ∈ ((heuristicRun nba dec σs w n).comps j).sets
      ⟨0, by have := h1n; omega⟩ := by
    have := weak_mem_sets_zero_of_arity_one (c := (heuristicRun nba dec σs w n).comps j)
      h1n hq
    simpa using this
  obtain ⟨e, hsl, hqe, _hne, her⟩ :=
    heuristicBreakpointPruneSlice nba (heuristicRun nba dec σs w n) (w n) j hbrk hprt_acc
      h1n hq0 htr (hprt_acc hprt) hprt dec
  rw [RawState.greenFam_eq]
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule, deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨e, hsl ▸ List.mem_singleton_self e, her.trans hrn.symm, u (n + 1), hqe,
    hprt_acc hprt⟩

/-- **Breakpoint red-event elimination:** on the tracked tail, every red rank of
    the global family is strictly above the stable breakpoint rank. -/
lemma heuristicBreakpointRedRankGt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ h : 0 < ((heuristicRun nba dec σs w n).comps j).arity,
        ((heuristicRun nba dec σs w n).comps j).arity = 1 ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank ⟨0, h⟩).val)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {n : ℕ} (hn : M ≤ n) {k : ℕ}
    (hred : k ∈ (heuristicRun nba dec σs w n).redFam (heuristicFamily nba) nba (w n) dec) :
    r n < k := by
  by_contra hle
  have hkR : k ≤ r n := by omega
  have hnN : N ≤ n := le_trans hM hn
  obtain ⟨hpos, h1n, hrn⟩ := hr n hnN
  have hn1 : N ≤ n + 1 := by omega
  obtain ⟨_hpos1, h1n1, _hrn1⟩ := hr (n + 1) hn1
  have hq0 : u n ∈ ((heuristicRun nba dec σs w n).comps j).sets
      ⟨0, by omega⟩ := by
    have := weak_mem_sets_zero_of_arity_one (c := (heuristicRun nba dec σs w n).comps j)
      h1n (htrack n hnN)
    simpa using this
  obtain ⟨e, hsl, hqe, _hne, her⟩ :=
    heuristicBreakpointPruneSlice nba (heuristicRun nba dec σs w n) (w n) j hbrk hprt_acc
      h1n hq0 (hrun n) (hprt_acc (hprt (n + 1) (by omega)))
      (hprt (n + 1) (by omega)) dec
  -- final rank = rankShift of the old singleton rank
  obtain ⟨_har, hval⟩ :=
    heuristicBreakpointFinalHeadRank nba (heuristicRun nba dec σs w n) (w n) j hbrk hprt_acc
      h1n hq0 (hrun n) (hprt_acc (hprt (n + 1) (by omega))) (hprt (n + 1) (by omega)) dec σs
  have hval' : r (n + 1)
      = rankShift ((heuristicRun nba dec σs w n).allRanksFam (heuristicFamily nba) nba
          (w n) dec σs) (r n) := by
    rw [show r (n + 1) = (((heuristicRun nba dec σs w (n + 1)).comps j).rank
        ⟨0, by omega⟩).val from _hrn1]
    rw [show (((heuristicRun nba dec σs w (n + 1)).comps j).rank
        ⟨0, by omega⟩).val
        = rankShift ((heuristicRun nba dec σs w n).allRanksFam (heuristicFamily nba) nba
            (w n) dec σs) (((heuristicRun nba dec σs w n).comps j).rank
              ⟨0, by omega⟩).val from by simpa [heuristicRun] using hval]
    rw [hrn]
  have hRshift : rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) (r n) = r n := by
    rw [← hval', hconst n hn]
  -- r n is in the raw merged pool
  have hms : (heuristicRun nba dec σs w n).mergedFam (heuristicFamily nba) nba (w n) dec σs j
      = [e] := by
    have h0 : 0 < ((heuristicRun nba dec σs w n).pruneCompFam (heuristicFamily nba)
        nba (w n) dec j).slice.length := by rw [hsl]; simp
    rw [RawState.mergedPosFam (heuristicRun nba dec σs w n) (heuristicFamily nba)
      nba (w n) dec σs j h0]
    rw [mergeSlice_transport hsl]
    exact mergeSliceSingleton e _
  have hRmem : r n ∈ (heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs := by
    rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq]
    refine List.mem_flatten.mpr ⟨[e.r], ?_, ?_⟩
    · rw [List.mem_ofFn]
      refine ⟨j, ?_⟩
      rw [hms]
      rfl
    · simp [her, hrn]
  have hnod := RawState.allRanksFam_nodup (heuristicFamily nba) nba
    (heuristicRun nba dec σs w n) (w n) dec σs
  have hdense := mem_lt_of_rankShift_self hnod hRshift
  have hkall : k ∈ (heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs := by
    rcases lt_or_eq_of_le hkR with hklt | rfl
    · exact hdense k hklt
    · exact hRmem
  exact heuristicRedFam_not_mem_allRanks nba (heuristicRun nba dec σs w n) (w n) dec σs
    hred hkall

/-- **Breakpoint event-green condition:** a tracked accepting run in an
    accepting-SCC breakpoint tuple gives the event-green condition for the
    global minimal dominating rank once the singleton rank stabilizes. -/
lemma heuristicBreakpointEventGreenFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ h : 0 < ((heuristicRun nba dec σs w n).comps j).arity,
        ((heuristicRun nba dec σs w n).comps j).arity = 1 ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank ⟨0, h⟩).val)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  let R : ℕ := r M
  have hrconst : ∀ n ≥ M, r n = R := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hconst n hn, ih]
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      R ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro M'
    obtain ⟨m, hmM, hacc⟩ := hinf (max M M' + 1)
    refine ⟨m - 1, by omega, ?_⟩
    have hstep : m - 1 + 1 = m := by omega
    rw [← hstep] at hacc
    have hnM : M ≤ m - 1 := by omega
    have hnN : N ≤ m - 1 := le_trans hM hnM
    obtain ⟨hpos, h1n, hrn⟩ := hr (m - 1) hnN
    have hprt' : u (m - 1 + 1) ∈ (extSetup nba).prt j := by
      rw [hstep]
      exact hprt m (by omega)
    have h := heuristicBreakpointGreenMem nba dec σs w j (m - 1) hbrk hprt_acc
      h1n hrn (htrack (m - 1) hnN) (hrun (m - 1)) hprt'
    rwa [hrconst (m - 1) hnM] at h
  have hRfreq : ∃ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec ≤ R :=
    hgreenfreq.mono fun n hn =>
      RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec (Set.mem_union_left _ hn)
  have hkR : k ≤ R := by
    by_contra hlt
    have hlt' : R < k := by omega
    obtain ⟨M', hM'⟩ := Filter.eventually_atTop.mp hdom
    rw [Filter.frequently_atTop] at hRfreq
    obtain ⟨n, hnM', hle⟩ := hRfreq (max M' M)
    have hdomn : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec :=
      hM' n (le_trans (le_max_left _ _) hnM')
    omega
  refine Filter.eventually_atTop.2 ⟨M, fun n hn hmk => ?_⟩
  have hrn : r n = R := hrconst n hn
  obtain ⟨hpos, h1n, hr0⟩ := hr n (le_trans hM hn)
  have hRpool : R < (heuristicRun nba dec σs w n).poolSize := by
    rw [← hrn, hr0]
    exact (((heuristicRun nba dec σs w n).comps j).rank ⟨0, hpos⟩).isLt
  have hstep_le : (heuristicRun nba dec σs w n).poolSize
      ≤ (heuristicRun nba dec σs w n).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w n
  have hRlt : R < (heuristicRun nba dec σs w n).stepPool + (extSetup nba).m + 1 := by
    omega
  have hmemKF : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec :=
    mKFam_mem_events_of_le (heuristicFamily nba) nba (heuristicRun nba dec σs w n) (w n) dec
      (by rw [hmk]; exact hkR) hRlt
  rw [hmk] at hmemKF
  rw [RawState.eventsFam_eq, Set.mem_union] at hmemKF
  rcases hmemKF with hg | hrred
  · exact hg
  · have := heuristicBreakpointRedRankGt nba dec σs w j N hbrk hprt_acc htrack hrun hprt
      hr hM hconst hn hrred
    omega

/-- **From-`N` breakpoint event-green from tracking alone.** -/
lemma heuristicBreakpointEventGreenOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  obtain ⟨r, M, hM, hr, hconst⟩ :=
    heuristicBreakpointRankFrom nba dec σs w j N hbrk hprt_acc htrack hrun hprt
  exact heuristicBreakpointEventGreenFrom nba dec σs w j N hbrk hprt_acc htrack hrun hinf
    hprt hr hM hconst hdom

/-- **Breakpoint terminal-regime reduction:** an accepting run tracked from `N`
    in an accepting-SCC breakpoint tuple yields `TailSoundFam`. -/
lemma heuristicBreakpointTailSoundFamOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    TailSoundFam (heuristicFamily nba) nba dec σs w j N := by
  obtain ⟨k, _hkbound, hdom, hhits⟩ := heuristicExistsMKFamEvent nba dec σs w
  exact heuristicTailSoundFamOfEventGreen nba dec σs w j N hstart hrun hinf htrack k hdom hhits
    (heuristicBreakpointEventGreenOfTracked nba dec σs w j N hbrk hprt_acc htrack hrun hinf
      hprt hdom)

/-- A successor of a background-store state that stays in a
    deterministic/standard tuple's responsibility set is relocated into that
    tuple: the store step puts it in the relocation wall. -/
lemma heuristicRelocQtOfMemStoreOfPrt (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule ∨
      (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {q q' : Q} (hstore : q ∈ s.store) (htr : nba.Tr q x q')
    (hprt : q' ∈ (extSetup nba).prt i) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  have hstepStore : q' ∈ s.stepStoreFam (heuristicFamily nba) nba x := by
    rw [RawState.stepStoreFam, RawState.stepStoreOf, admissibleStore, backgroundStoreRule_step]
    exact ⟨LTS.mem_setImage.mpr ⟨q, hstore, htr⟩, Set.mem_univ _⟩
  have hU : q' ∈ Relocate.U (extSetup nba) := by
    rw [Relocate.U]
    exact Set.mem_iUnion.mpr ⟨i, hprt⟩
  have hwall : q' ∈ s.WallFam (heuristicFamily nba) nba x := by
    rw [RawState.WallFam]
    exact Set.mem_union_left _ ⟨by simpa using hstepStore, hU⟩
  by_cases hstep : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt
  · rcases hrule with h | h
    · rw [RawState.relocCompFam_eq, h]
      simp only [deterministicComponentRule]
      rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
        (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
        (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
      exact Or.inl ⟨hstep, fun hqW => hqW.2 hprt⟩
    · rw [RawState.relocCompFam_eq, h]
      simp only [standardComponentRule]
      rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
        (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
        (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
      exact Or.inl ⟨hstep, fun hqW => hqW.2 hprt⟩
  · have hnew : q' ∈ s.SnewFam (heuristicFamily nba) nba x i := ⟨⟨hwall, hprt⟩, hstep⟩
    rcases hrule with h | h
    · rw [RawState.relocCompFam_eq, h]
      simp only [deterministicComponentRule]
      rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
        (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
        (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
      exact Or.inr hnew
    · rw [RawState.relocCompFam_eq, h]
      simp only [standardComponentRule]
      rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
        (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
        (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
      exact Or.inr hnew

/-- **Settling implies tracking (deterministic/standard tuples):** a run that
    stays in `prt i` from `N` is tracked by tuple `i` from `N+1` on.  At `N+1`
    the successor comes either from the tracked tuple or from the background
    store, and both roads lead into the relocated tuple. -/
lemma heuristicRunTrackedFromOfMemPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (N : ℕ)
    (hrule : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule ∨
      (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i) :
    ∀ n ≥ N + 1, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt := by
  have hbase : u (N + 1) ∈ ((heuristicRun nba dec σs w (N + 1)).comps i).Qt := by
    rw [heuristicRun_succ]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    have hN := heuristicRunMemCompOrStoreOfMemPrt nba dec σs w hstart hrun i N hprt N le_rfl
    rcases hN with hmem | hstore
    · rcases hrule with h | h
      · exact relocCompFamQtOfMemCompOfMemPrtOfDeterministic (heuristicFamily nba)
          nba _ (w N) i h (by simpa [heuristicRun] using hmem) (hrun N)
          (hprt (N + 1) (by omega))
      · exact RawState.relocCompFamQtOfMemCompOfMemPrtOfStandard (heuristicFamily nba) nba _
          (w N) i h (by simpa [heuristicRun] using hmem) (hrun N)
          (hprt (N + 1) (by omega))
    · exact heuristicRelocQtOfMemStoreOfPrt nba _ (w N) i hrule
        (by simpa [heuristicRun] using hstore) (hrun N) (hprt (N + 1) (by omega))
  exact heuristicRunMemCompOfMemPrtFrom nba dec σs w
    (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) i (N + 1) hbase
    (fun n hn => hprt n (by omega)) hrun

/-- **Deterministic SCC sound analysis:** an accepting run that settles in a
    deterministic tuple's responsibility set yields `TailSoundFam` from the next
    step on. -/
lemma heuristicDetTailSoundFamOfSettles [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (j : Fin (extSetup nba).m) (N : ℕ)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    TailSoundFam (heuristicFamily nba) nba dec σs w j (N + 1) := by
  have htrack := heuristicRunTrackedFromOfMemPrt nba dec σs w j N (Or.inl hrule)
    hstart hrun hprt
  exact detTailSoundFamOfTracked nba dec σs w j (N + 1) hrule hstart hrun hinf htrack
    (fun n hn => hprt n (by omega))

open Set Cslib Automata

variable {Q Symbol : Type*}


/-- A stepped-store state has a stored predecessor. -/
lemma heuristicExistsPredOfMemStepStore (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) {q' : Q}
    (hq : q' ∈ s.stepStoreFam (heuristicFamily nba) nba x) :
    ∃ q ∈ s.store, nba.Tr q x q' := by
  rw [RawState.stepStoreFam, RawState.stepStoreOf, admissibleStore, backgroundStoreRule_step] at hq
  obtain ⟨q, hq, htr⟩ := LTS.mem_setImage.mp hq.1
  exact ⟨q, hq, htr⟩

/-- A relocation-wall state has a tracked predecessor. -/
lemma heuristicExistsPredOfMemWall (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) {q' : Q}
    (hq : q' ∈ s.WallFam (heuristicFamily nba) nba x) :
    ∃ q ∈ s.Tracked, nba.Tr q x q' := by
  rw [RawState.WallFam] at hq
  rcases hq with ⟨hstore, _hU⟩ | hWi
  · have hstore' : q' ∈ s.stepStoreFam (heuristicFamily nba) nba x := by
      simpa [admissibleStore] using hstore
    obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepStore nba s x hstore'
    exact ⟨q, RawState.mem_tracked.mpr (Or.inl hq), htr⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hWi
    have hstep : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt := hi.1
    have hpred : q' ∈ nba.setImage (s.comps i).Qt x := by
      rw [RawState.stepCompFam, RawState.stepCompOf] at hstep
      rcases admissibleRuleCases nba i with hstd | hdet | ⟨hacc, hbrk⟩
      · rw [hstd, standardComponentRule, MComponent.step_Qt] at hstep
        exact hstep
      · rw [hdet, deterministicComponentRule_step_Qt] at hstep
        exact hstep
      · rw [hbrk, acceptingBreakpointComponentRule, MComponent.step_Qt] at hstep
        exact hstep
    obtain ⟨q, hq, htr⟩ := LTS.mem_setImage.mp hpred
    exact ⟨q, RawState.mem_tracked.mpr (Or.inr ⟨i, hq⟩), htr⟩





/-- Tracked set of a breakpoint tuple at an empty step: the new incoming set
    plus the released background. -/
lemma heuristicRelocCompFam_Qt_breakpoint_of_empty (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅) :
    (s.relocCompFam (heuristicFamily nba) nba x i).Qt =
      s.SnewFam (heuristicFamily nba) nba x i
        ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i) := by
  have hin : Disjoint (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt := by
    rw [RawState.SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompFam_eq]
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_fst_Qt_of_empty ((extSetup nba).prt i)
    (s.stepCompFam (heuristicFamily nba) nba x i)
    (s.WiFam (heuristicFamily nba) nba x i)
    (s.SnewFam (heuristicFamily nba) nba x i)
    (s.stepStoreFam (heuristicFamily nba) nba x)
    (s.stepPool + i.val) (s.stepPool + (extSetup nba).m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt

/-- Tracked set of a breakpoint tuple at a nonempty step: the stepped set with
    wrong states removed. -/
lemma heuristicRelocCompFam_Qt_breakpoint_of_nonempty (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt ≠ ∅) :
    (s.relocCompFam (heuristicFamily nba) nba x i).Qt =
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt
        \ s.WiFam (heuristicFamily nba) nba x i := by
  have hin : Disjoint (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt := by
    rw [RawState.SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompFam_eq]
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_fst_Qt_of_nonempty ((extSetup nba).prt i)
    (s.stepCompFam (heuristicFamily nba) nba x i)
    (s.WiFam (heuristicFamily nba) nba x i)
    (s.SnewFam (heuristicFamily nba) nba x i)
    (s.stepStoreFam (heuristicFamily nba) nba x)
    (s.stepPool + i.val) (s.stepPool + (extSetup nba).m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt





/-- A stepped tuple state has a tuple predecessor. -/
lemma heuristicExistsPredOfMemStepComp (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q' : Q} (hq : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt) :
    ∃ q ∈ (s.comps i).Qt, nba.Tr q x q' := by
  have hpred : q' ∈ nba.setImage (s.comps i).Qt x := by
    rw [RawState.stepCompFam, RawState.stepCompOf] at hq
    rcases admissibleRuleCases nba i with hstd | hdet | ⟨hacc, hbrk⟩
    · rw [hstd, standardComponentRule, MComponent.step_Qt] at hq
      exact hq
    · rw [hdet, deterministicComponentRule_step_Qt] at hq
      exact hq
    · rw [hbrk, acceptingBreakpointComponentRule, MComponent.step_Qt] at hq
      exact hq
  exact LTS.mem_setImage.mp hpred





/-- Every relocated heuristic-family tuple state has a tracked predecessor. -/
lemma heuristicExistsPredOfMemReloc (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q' : Q} (hq : q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt) :
    ∃ q ∈ s.Tracked, nba.Tr q x q' := by
  have hstepTracked : ∀ {q' : Q}, q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt →
      ∃ q ∈ s.Tracked, nba.Tr q x q' := by
    intro q' hq'
    obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepComp nba s x i hq'
    exact ⟨q, RawState.mem_tracked.mpr (Or.inr ⟨i, hq⟩), htr⟩
  have hnewTracked : ∀ {q' : Q}, q' ∈ s.SnewFam (heuristicFamily nba) nba x i →
      ∃ q ∈ s.Tracked, nba.Tr q x q' := by
    intro q' hq'
    apply heuristicExistsPredOfMemWall nba s x
    rw [RawState.SnewFam] at hq'
    exact hq'.1.1
  have hstoreTracked : ∀ {q' : Q}, q' ∈ s.stepStoreFam (heuristicFamily nba) nba x →
      ∃ q ∈ s.Tracked, nba.Tr q x q' := by
    intro q' hq'
    obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepStore nba s x hq'
    exact ⟨q, RawState.mem_tracked.mpr (Or.inl hq), htr⟩
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [RawState.relocCompFam_eq, hstd] at hq
    simp only [standardComponentRule] at hq
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
      (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _] at hq
    rcases hq with ⟨hstep, _⟩ | hnew
    · exact hstepTracked hstep
    · exact hnewTracked hnew
  · rw [RawState.relocCompFam_eq, hdet] at hq
    simp only [deterministicComponentRule] at hq
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
      (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _] at hq
    rcases hq with ⟨hstep, _⟩ | hnew
    · exact hstepTracked hstep
    · exact hnewTracked hnew
  · by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · rw [heuristicRelocCompFam_Qt_breakpoint_of_empty nba s x i hbrk hQt] at hq
      rcases hq with hnew | hstore
      · exact hnewTracked hnew
      · exact hstoreTracked hstore.1
    · rw [heuristicRelocCompFam_Qt_breakpoint_of_nonempty nba s x i hbrk hQt] at hq
      exact hstepTracked hq.1





/-- A breakpoint tuple defers nothing at an empty step. -/
lemma heuristicRelocCompStoreFam_deferred_of_empty (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅) :
    (s.relocCompStoreFam (heuristicFamily nba) nba x i).2.1 = ∅ := by
  have hin : Disjoint (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt := by
    rw [RawState.SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompStoreFam_eq]
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_deferred_of_empty ((extSetup nba).prt i)
    (s.stepCompFam (heuristicFamily nba) nba x i)
    (s.WiFam (heuristicFamily nba) nba x i)
    (s.SnewFam (heuristicFamily nba) nba x i)
    (s.stepStoreFam (heuristicFamily nba) nba x)
    (s.stepPool + i.val) (s.stepPool + (extSetup nba).m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt

/-- A breakpoint tuple defers the wrong and incoming sets at a nonempty step. -/
lemma heuristicRelocCompStoreFam_deferred_of_nonempty (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt ≠ ∅) :
    (s.relocCompStoreFam (heuristicFamily nba) nba x i).2.1 =
      s.WiFam (heuristicFamily nba) nba x i
        ∪ s.SnewFam (heuristicFamily nba) nba x i := by
  have hin : Disjoint (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt := by
    rw [RawState.SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompStoreFam_eq]
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_deferred_of_nonempty ((extSetup nba).prt i)
    (s.stepCompFam (heuristicFamily nba) nba x i)
    (s.WiFam (heuristicFamily nba) nba x i)
    (s.SnewFam (heuristicFamily nba) nba x i)
    (s.stepStoreFam (heuristicFamily nba) nba x)
    (s.stepPool + i.val) (s.stepPool + (extSetup nba).m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt





/-- **One-step predecessor for the heuristic family:** every tracked successor
    state has a tracked predecessor. -/
lemma heuristicExistsPredOfMemFinalStep [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {q' : Q}
    (hq : q' ∈ (s.finalStepFam (heuristicFamily nba) nba x dec σs).Tracked) :
    ∃ q ∈ s.Tracked, nba.Tr q x q' := by
  rw [RawState.mem_tracked] at hq
  rcases hq with hstore | ⟨i, hi⟩
  · have hstore' : q' ∈ ((s.stepStoreFam (heuristicFamily nba) nba x \
      ⋃ j, (s.relocCompStoreFam (heuristicFamily nba) nba x j).2.2)
      ∪ ⋃ j, (s.relocCompStoreFam (heuristicFamily nba) nba x j).2.1) := by
      simpa [RawState.finalStepFam, RawState.finalStepOf, RawState.relocStateFam,
        RawState.relocStoreOf, admissibleStore,
        backgroundStoreRule_relocate] using hstore
    rcases hstore' with hstep | hdefer
    · obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepStore nba s x hstep.1
      exact ⟨q, RawState.mem_tracked.mpr (Or.inl hq), htr⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hdefer
      rcases admissibleRuleCases nba j with hstd | hdet | ⟨hacc, hbrk⟩
      · rw [RawState.relocCompStoreFam_eq, hstd] at hj
        simp [standardComponentRule] at hj
      · rw [RawState.relocCompStoreFam_eq, hdet] at hj
        simp at hj
      · by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅
        · rw [heuristicRelocCompStoreFam_deferred_of_empty nba s x j hbrk hQt] at hj
          exact absurd hj (by simp)
        · rw [heuristicRelocCompStoreFam_deferred_of_nonempty nba s x j hbrk hQt] at hj
          rcases hj with hwrong | hincoming
          · obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepComp nba s x j
              (hq := hwrong.1)
            exact ⟨q, RawState.mem_tracked.mpr (Or.inr ⟨j, hq⟩), htr⟩
          · apply heuristicExistsPredOfMemWall nba s x
            rw [RawState.SnewFam] at hincoming
            exact hincoming.1.1
  · have hrel := RawState.finalCompCFam_Qt_subset_relocCompFam
      (heuristicFamily nba) nba s x dec σs i hi
    exact heuristicExistsPredOfMemReloc nba s x i hrel





/-- **Reachability of heuristic-family tracked states:** every tracked state of
    the heuristic run is reachable by an NBA run prefix. -/
theorem heuristicTrackedRunReach [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) {q : Q}
    (hq : q ∈ (heuristicRun nba dec σs w n).Tracked) :
    BreakpointReach.ReachAt nba w n q := by
  induction n generalizing q with
  | zero =>
    refine ⟨fun _ => q, ?_, ?_, rfl⟩
    · have hinit : q ∈ (RawState.initFam (backgroundStoreRule (Set.univ : Set Q))
          nba (extSetup nba)).Tracked := by
        simpa [heuristicRun_zero, admissibleStore] using hq
      rwa [RawState.initFam_tracked nba (extSetup nba) (Set.univ : Set Q)] at hinit
    · intro k hk
      omega
  | succ n ih =>
    have hq' : q ∈ ((heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
        nba (w n) dec σs).Tracked := by
      simpa only [heuristicRun_succ] using hq
    obtain ⟨p, hp, htr⟩ :=
      heuristicExistsPredOfMemFinalStep nba (heuristicRun nba dec σs w n) (w n) dec σs hq'
    obtain ⟨u, hu0, hustep, hun⟩ := ih hp
    refine ⟨fun k => if k ≤ n then u k else q, ?_, ?_, ?_⟩
    · simpa using hu0
    · intro k hk
      by_cases hkn : k < n
      · have h1 : k ≤ n := le_of_lt hkn
        have h2 : k + 1 ≤ n := Nat.succ_le_of_lt hkn
        simpa [h1, h2] using hustep k hkn
      · have hk_eq : k = n := by omega
        subst k
        have h1 : n ≤ n := le_rfl
        have h2 : ¬ n + 1 ≤ n := by omega
        simpa [h1, h2, hun] using htr
    · have h : ¬ n + 1 ≤ n := by omega
      simp [h]

/-- A nonempty heuristic-family green set at a step yields a reachable NBA
    state at the next time. -/
lemma heuristicGreenFam_reach [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ)
    (hgreen : ((heuristicRun nba dec σs w n).greenFam
      (heuristicFamily nba) nba (w n) dec).Nonempty) :
    ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q := by
  obtain ⟨a, ha⟩ := hgreen
  rw [RawState.greenFam_eq] at ha
  simp only [Set.mem_iUnion] at ha
  obtain ⟨i, hi⟩ := ha
  have hfinish : ∀ {q : Q}, q ∈ ((heuristicRun nba dec σs w n).relocCompFam
      (heuristicFamily nba) nba (w n) i).Qt →
      ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q := by
    intro q hq
    have hqfinal : q ∈ ((heuristicRun nba dec σs w (n + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact RawState.relocCompFam_Qt_subset_finalCompCFam (heuristicFamily nba)
        nba (heuristicRun nba dec σs w n) (w n) dec σs i hq
    refine ⟨q, heuristicTrackedRunReach nba dec σs w (n + 1) ?_⟩
    rw [RawState.mem_tracked]
    exact Or.inr ⟨i, hqfinal⟩
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [hstd] at hi
    simp only [standardComponentRule] at hi
    obtain ⟨himg, _⟩ := (green_iff_in_slice_and_ranksAtEmpty
      ((heuristicRun nba dec σs w n).relocCompFam (heuristicFamily nba) nba (w n) i).toPreSlice
      a).mp (by simpa [RawState.pruneCompFam] using hi)
    obtain ⟨e, he, her⟩ := List.mem_map.mp himg
    have hne : e.s.Nonempty := prune_keeps_nonempty _ e he
    obtain ⟨q, hq⟩ := hne
    exact hfinish (q := q) (RawState.pruneCompFam_entry_mem_reloc (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec i (by simpa [RawState.pruneCompFam] using he) hq)
  · rw [hdet] at hi
    simp only [deterministicComponentRule, Set.mem_ofPred_eq] at hi
    obtain ⟨e, he, _her, q, hq, _hacc⟩ := hi
    exact hfinish (q := q) (RawState.pruneCompFam_entry_mem_reloc (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec i (by simpa [RawState.pruneCompFam] using he) hq)
  · rw [hbrk] at hi
    simp only [acceptingBreakpointComponentRule, deterministicComponentRule,
      Set.mem_ofPred_eq] at hi
    obtain ⟨e, he, _her, q, hq, _hacc⟩ := hi
    exact hfinish (q := q) (RawState.pruneCompFam_entry_mem_reloc (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec i (by simpa [RawState.pruneCompFam] using he) hq)

/-- **DPA soundness on all-accepting NBAs:** if every state is accepting, an
    accepting run of the heuristic DPA yields an infinite (hence accepting) NBA
    run, via infinitely many green events and reachability. -/
theorem heuristicDPAFam_sound_of_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hacc : nba.accept = Set.univ) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w →
      ωAcceptor.Accepts nba w := by
  intro h
  obtain ⟨e, heven, hinf, _hmin⟩ := h
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      ((heuristicRun nba dec σs w n).greenFam
        (heuristicFamily nba) nba (w n) dec).Nonempty := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N
    obtain ⟨n, hn, hpn⟩ := hinf N
    refine ⟨n, hn, ?_⟩
    have hpn' : (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec = e := by
      have h' := hpn
      rw [pluginDPAFamFaithful_prioSeq] at h'
      simpa [heuristicRun] using h'
    have heven' : Even ((heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) := by
      rw [hpn']
      exact heven
    exact Set.nonempty_of_mem
      ((RawState.even_prioFamFaithful_iff (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec).mp heven')
  have hreachfreq : ∃ᶠ n in Filter.atTop,
      ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q :=
    hgreenfreq.mono (fun n hn => heuristicGreenFam_reach nba dec σs w n hn)
  have hreachfreq' : ∃ᶠ m in Filter.atTop, ∃ q : Q, BreakpointReach.ReachAt nba w m q := by
    rw [Filter.frequently_atTop] at hreachfreq ⊢
    intro N
    obtain ⟨n, hn, q, hq⟩ := hreachfreq (N + 1)
    exact ⟨n + 1, by omega, q, hq⟩
  obtain ⟨u, hu0, hustep⟩ :=
    BreakpointSound.exists_infinite_run_of_frequently_reach nba w hreachfreq'
  refine ⟨u, ⟨hu0, hustep⟩, ?_⟩
  exact Filter.Frequently.of_forall (fun n => by simp [hacc])

/-- A `TailSoundFam` for the heuristic family makes its faithful DPA accept the
    word; this is the transfer half of the soundness assembly. -/
lemma heuristicTailSoundTransfer [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (N : ℕ)
    (h : TailSoundFam (heuristicFamily nba) nba dec σs w i N) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w :=
  pluginDPAFam_accepts_of_tailSoundFam (heuristicFamily nba) nba dec σs w i N h

/-- **Breakpoint persistence:** a tracked breakpoint-tuple successor that stays
    in the tuple's responsibility set remains in the relocated tuple. -/
lemma heuristicRelocCompFamQtOfMemCompOfMemPrtOfBreakpoint
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (s : RawState Q (extSetup nba)) (x : Symbol)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    {q q' : Q} (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q')
    (hprt : q' ∈ (extSetup nba).prt i) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  have hstep : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt :=
    heuristicStepCompOfMemComp nba s x i hq htr
  have hne : (s.stepCompFam (heuristicFamily nba) nba x i).Qt ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨q', hstep⟩
  rw [heuristicRelocCompFam_Qt_breakpoint_of_nonempty nba s x i hbrk hne]
  refine ⟨hstep, ?_⟩
  rw [RawState.WiFam]
  exact fun hqW => hqW.2 hprt

/-- **Breakpoint set iteration:** at a nonempty step, the next breakpoint tuple
    is exactly the successor image of the current set, intersected with the
    responsibility set. -/
lemma heuristicBreakpointFinalCompQt_eq_image [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hne : (s.stepCompFam (heuristicFamily nba) nba x j).Qt.Nonempty)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).Qt)
      = nba.setImage ((s.comps j).Qt) x ∩ (extSetup nba).prt j := by
  have hsub1 : (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).Qt)
      ⊆ (s.relocCompFam (heuristicFamily nba) nba x j).Qt :=
    RawState.finalCompCFam_Qt_subset_relocCompFam (heuristicFamily nba) nba s x dec σs j
  have hsub2 : (s.relocCompFam (heuristicFamily nba) nba x j).Qt
      ⊆ (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).Qt) :=
    RawState.relocCompFam_Qt_subset_finalCompCFam (heuristicFamily nba) nba s x dec σs j
  have hreloc := heuristicRelocCompFam_Qt_breakpoint_of_nonempty nba s x j hbrk
    (Set.Nonempty.ne_empty hne)
  have hstep : ((s.stepCompFam (heuristicFamily nba) nba x j).Qt)
      = nba.setImage ((s.comps j).Qt) x := by
    rw [RawState.stepCompFam, RawState.stepCompOf]
    rw [hbrk, acceptingBreakpointComponentRule, MComponent.step_Qt]
  ext q
  constructor
  · intro hq
    have hqreloc := hsub1 hq
    rw [hreloc] at hqreloc
    refine ⟨?_, ?_⟩
    · rw [hstep] at hqreloc
      exact hqreloc.1
    · by_contra hprt
      exact hqreloc.2 (by rw [RawState.WiFam]; exact ⟨hqreloc.1, hprt⟩)
  · rintro ⟨himg, hprt⟩
    apply hsub2
    rw [hreloc, hstep]
    exact ⟨himg, fun hqW => hqW.2 hprt⟩

/-- **Breakpoint release:** a stored successor in the responsibility set enters
    the tuple at a breakpoint. -/
lemma heuristicStoreSuccMemRelocOfBreakpoint (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅)
    {q q' : Q} (hstore : q ∈ s.store) (htr : nba.Tr q x q')
    (hprt : q' ∈ (extSetup nba).prt i) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  have hstepStore : q' ∈ s.stepStoreFam (heuristicFamily nba) nba x := by
    rw [RawState.stepStoreFam, RawState.stepStoreOf, admissibleStore, backgroundStoreRule_step]
    exact ⟨LTS.mem_setImage.mpr ⟨q, hstore, htr⟩, Set.mem_univ _⟩
  rw [heuristicRelocCompFam_Qt_breakpoint_of_empty nba s x i hbrk hQt]
  exact Or.inr ⟨hstepStore, hprt⟩

lemma heuristicBreakpointTrackedFromBreakpoint [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (N n : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hn : N ≤ n)
    (hQt : ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) i).Qt = ∅)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ m, nba.Tr (u m) (w m) (u (m + 1)))
    (hprt : ∀ m ≥ N, u m ∈ (extSetup nba).prt i) :
    ∀ m ≥ n + 1, u m ∈ ((heuristicRun nba dec σs w m).comps i).Qt := by
  have hbase : u (n + 1) ∈ ((heuristicRun nba dec σs w (n + 1)).comps i).Qt := by
    have hNn : N ≤ n := hn
    have hor := heuristicRunMemCompOrStoreOfMemPrt nba dec σs w hstart hrun i N hprt n hNn
    rw [heuristicRun_succ]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    rcases hor with hmem | hstore
    · have hstep : u (n + 1) ∈
          ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) i).Qt :=
        heuristicStepCompOfMemComp nba _ (w n) i hmem (hrun n)
      rw [hQt] at hstep
      exact absurd hstep (by simp)
    · exact heuristicStoreSuccMemRelocOfBreakpoint nba _ (w n) i hbrk hQt
        hstore (hrun n) (hprt (n + 1) (by omega))
  exact heuristicRunMemCompOfMemPrtFrom nba dec σs w
    (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) i (n + 1) hbase
    (fun m hm => hprt m (by omega)) hrun

/-- The stepped component's tracked set is the successor image of the current
    tuple set, uniformly across the three rules. -/
lemma heuristicStepCompQt_eq_image (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m) :
    ((s.stepCompFam (heuristicFamily nba) nba x i).Qt)
      = nba.setImage ((s.comps i).Qt) x := by
  rw [RawState.stepCompFam, RawState.stepCompOf]
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [hstd, standardComponentRule, MComponent.step_Qt]
  · rw [hdet, deterministicComponentRule_step_Qt]
  · rw [hbrk, acceptingBreakpointComponentRule, MComponent.step_Qt]

lemma heuristicBreakpointCompsNonemptyOfNoBreakpoints [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hnobrk : ∀ n ≥ N,
      ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) j).Qt.Nonempty) :
    ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps j).Qt.Nonempty := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    by_contra h
    have hempty : ((heuristicRun nba dec σs w N).comps j).Qt = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp h
    have hstep : ((heuristicRun nba dec σs w N).stepCompFam
        (heuristicFamily nba) nba (w N) j).Qt = ∅ := by
      rw [heuristicStepCompQt_eq_image, hempty, LTS.setImage_empty]
    exact (Set.not_nonempty_iff_eq_empty.mpr hstep) (hnobrk N le_rfl)
  | succ m hm ih =>
    by_contra h
    have hempty : ((heuristicRun nba dec σs w (m + 1)).comps j).Qt = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp h
    have hstep : ((heuristicRun nba dec σs w (m + 1)).stepCompFam
        (heuristicFamily nba) nba (w (m + 1)) j).Qt = ∅ := by
      rw [heuristicStepCompQt_eq_image, hempty, LTS.setImage_empty]
    exact (Set.not_nonempty_iff_eq_empty.mpr hstep) (hnobrk (m + 1) (by omega))

/-- **König extraction for a never-breaking breakpoint tuple:** a breakpoint
    tuple whose set stays nonempty and whose step is never empty contains an
    infinite tracked accepting run. -/
lemma heuristicBreakpointTrackedRunOfNoBreakpoints [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hne : ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps j).Qt.Nonempty)
    (hstep : ∀ n ≥ N,
      ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) j).Qt.Nonempty)
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept) :
    ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
      (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
      (∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt) ∧
      (∀ n ≥ N, u n ∈ nba.accept) := by
  let S : ℕ → Set Q := fun m => ((heuristicRun nba dec σs w (N + m)).comps j).Qt
  let R : ℕ → Q → Q → Prop := fun m q q' => nba.Tr q (w (N + m)) q'
  have hS : ∀ m, (S m).Nonempty := fun m => hne (N + m) (by omega)
  have hSfin : ∀ m, (S m).Finite := fun m => (S m).toFinite
  have hR : ∀ m q', q' ∈ S (m + 1) → ∃ q ∈ S m, R m q q' := by
    intro m q' hq'
    have hsucc : S (m + 1)
        = ((((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
            nba (w (N + m)) dec σs).comps j).Qt) := by
      dsimp only [S]
      rw [show N + (m + 1) = (N + m) + 1 from by omega, heuristicRun_succ]
    rw [hsucc] at hq'
    have heq := heuristicBreakpointFinalCompQt_eq_image nba
      (heuristicRun nba dec σs w (N + m)) (w (N + m)) j hbrk
      (hstep (N + m) (by omega)) dec σs
    rw [heq] at hq'
    obtain ⟨q, hq, htr⟩ := LTS.mem_setImage.mp hq'.1
    exact ⟨q, hq, htr⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite S R hS hSfin hR
  have hf0tracked : f 0 ∈ (heuristicRun nba dec σs w N).Tracked := by
    rw [RawState.mem_tracked]
    exact Or.inr ⟨j, hfS 0⟩
  obtain ⟨v, hv0, hvstep, hvN⟩ := heuristicTrackedRunReach nba dec σs w N hf0tracked
  let u : ℕ → Q := fun n => if n ≤ N then v n else f (n - N)
  have hu_zero : u 0 = v 0 := by simp [u]
  have hu_N : u N = f 0 := by
    have h : u N = v N := by simp [u]
    rw [h, hvN]
  have hu_step : ∀ n, nba.Tr (u n) (w n) (u (n + 1)) := by
    intro n
    by_cases hn : n < N
    · have h1 : n ≤ N := le_of_lt hn
      have h2 : n + 1 ≤ N := Nat.succ_le_of_lt hn
      have hu : u n = v n := by simp [u, h1]
      have hu' : u (n + 1) = v (n + 1) := by simp [u, h2]
      rw [hu, hu']
      exact hvstep n hn
    · by_cases hnN : n = N
      · subst n
        have h2 : ¬ N + 1 ≤ N := by omega
        have hu : u N = f 0 := hu_N
        have hu' : u (N + 1) = f (N + 1 - N) := by simp [u, h2]
        rw [hu, hu', show N + 1 - N = 1 from by omega]
        simpa [R] using hfR 0
      · have hgt : N < n := by omega
        have h1 : ¬ n ≤ N := by omega
        have h2 : ¬ n + 1 ≤ N := by omega
        have hu : u n = f (n - N) := by simp [u, h1]
        have hu' : u (n + 1) = f (n + 1 - N) := by simp [u, h2]
        rw [hu, hu', show n + 1 - N = (n - N) + 1 from by omega]
        have h := hfR (n - N)
        simpa [R, show N + (n - N) = n from by omega] using h
  have hu_track : ∀ n ≥ N, u n ∈ S (n - N) := by
    intro n hn
    by_cases hnN : n = N
    · subst n
      rw [hu_N]
      simpa using hfS 0
    · have h1 : ¬ n ≤ N := by omega
      have hu : u n = f (n - N) := by simp [u, h1]
      rw [hu]
      exact hfS (n - N)
  refine ⟨u, ?_, hu_step, ?_, ?_⟩
  · rw [hu_zero]; exact hv0
  · intro n hn
    have h := hu_track n hn
    have hidx : N + (n - N) = n := by omega
    rwa [show S (n - N) = ((heuristicRun nba dec σs w n).comps j).Qt from by
      dsimp only [S]; rw [hidx]] at h
  · intro n hn
    have hmem : u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt := by
      have h := hu_track n hn
      have hidx : N + (n - N) = n := by omega
      rwa [show S (n - N) = ((heuristicRun nba dec σs w n).comps j).Qt from by
        dsimp only [S]; rw [hidx]] at h
    exact hprt_acc (heuristicRunCompsQtSubsetPrt nba dec σs w j n hmem)

/-- **Breakpoint sound analysis from settling:** an accepting run settling in an
    all-accepting breakpoint tuple yields `TailSoundFam`, either because the
    first breakpoint releases it into the tuple, or because a never-breaking
    tuple contains an infinite tracked accepting run by König extraction. -/
lemma heuristicBreakpointTailSoundFamOfSettlesAcc [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    ∃ M, TailSoundFam (heuristicFamily nba) nba dec σs w j M := by
  by_cases hbrkEv : ∃ n ≥ N,
      ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) j).Qt = ∅
  · obtain ⟨n, hn, hQt⟩ := hbrkEv
    have htrack := heuristicBreakpointTrackedFromBreakpoint nba dec σs w j N n hbrk hn hQt
      hstart hrun hprt
    exact ⟨n + 1, heuristicBreakpointTailSoundFamOfTracked nba dec σs w j (n + 1) hbrk
      hprt_acc hstart hrun hinf htrack (fun m hm => hprt m (by omega))⟩
  · push Not at hbrkEv
    have hstepne : ∀ n ≥ N,
        ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) j).Qt.Nonempty :=
      hbrkEv
    have hne := heuristicBreakpointCompsNonemptyOfNoBreakpoints nba dec σs w j N hstepne
    obtain ⟨v, hv0, hvrun, hvtrack, hvacc⟩ :=
      heuristicBreakpointTrackedRunOfNoBreakpoints nba dec σs w j N hbrk hne hstepne hprt_acc
    have hvinf : ∃ᶠ n in Filter.atTop, v n ∈ nba.accept :=
      (Filter.eventually_atTop.2 ⟨N, hvacc⟩).frequently
    exact ⟨N, heuristicBreakpointTailSoundFamOfTracked nba dec σs w j N hbrk hprt_acc
      hv0 hvrun hvinf hvtrack
      (fun n hn => heuristicRunCompsQtSubsetPrt nba dec σs w j n (hvtrack n hn))⟩

/-- Reduced heuristic-family language interface: sound analysis (NBA accepts →
    `TailSoundFam`), complete analysis (DPA accepts → `TailCompleteFam`), and
    the completeness transfer.  The sound transfer is discharged by
    `pluginDPAFam_accepts_of_tailSoundFam`.  The final instantiated theorem is
    `heuristicDPAFam_language` in
    `Modular/HeuristicComposition/Generic/DetTransfer.lean`. -/
theorem heuristicDPAFam_language_of_analyses [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hSoundAnalysis : ωAcceptor.Accepts nba w →
      ∃ (i : Fin (extSetup nba).m) (N : ℕ),
        TailSoundFam (heuristicFamily nba) nba dec σs w i N)
    (hCompleteAnalysis : ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w →
      ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
        TailCompleteFam (heuristicFamily nba) nba dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r →
        ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  pluginDPAFam_complete (heuristicFamily nba) nba dec σs w hSoundAnalysis
    (fun i N hS => pluginDPAFam_accepts_of_tailSoundFam (heuristicFamily nba) nba dec σs w i N hS)
    hCompleteAnalysis hCompleteTransfer

/-- **Family `stepRegime` ingredient:** a tracked successor inside the
    responsibility set makes the prune slice nonempty. -/
lemma heuristicPruneSliceNonemptyOfMemPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {u u' : Q} (hq : u ∈ (s.comps i).Qt) (htr : nba.Tr u x u')
    (hprt : u' ∈ (extSetup nba).prt i) :
    0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
  have hrel := heuristicRelocCompQtOfMemCompOfMemPrt nba s x i hq htr hprt
  have hqU : u' ∈ ⋃ j : Fin ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
      (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).get j).s := by
    rwa [← MacroState.toPreSlice_Qt] at hrel
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hqU
  obtain ⟨e', he', _⟩ := nonempty_entry_survives_prune
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).get j)
    (List.get_mem _ _) ⟨u', hj⟩
  exact List.length_pos_iff_exists_mem.mpr ⟨e', by simpa [RawState.pruneCompFam] using he'⟩

end LeanNbadet.Determinize.GenericHeuristic
