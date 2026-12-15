/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Correctness
public import LeanNbadet.Determinize.Modular.ProfileMonoReloc
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.TimeShift
public import LeanNbadet.Determinize.Modular.GoodSet
public import LeanNbadet.Determinize.Modular.TerminalRegime
public import LeanNbadet.Determinize.Modular.BufferDag
public import LeanNbadet.Determinize.Correctness.Soundness.Basic
public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound
public import LeanNbadet.Prelim.Konig
public import LeanNbadet.Automata.Acceptance

/-!
# Direct modular tail engine

The thesis-faithful direct correctness proof of the modular DPA: the
priority/parity facts, the SCC terminal-tuple reduction, the soundness transfer,
the completeness analysis, and the checkpoint-König transfer.  This module is
the shared prelude for the direct proof chain; it does not go through the
generic heuristic engine.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}

namespace MacroState

variable [Fintype Q]


/-- A green rank of a tuple's prune is the rank of a nonempty entry of the
    pruned slice (the rank survives and marked an emptied position). -/
lemma exists_slice_entry_of_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {r : ℕ}
    (h : r ∈ (mPruneOf nba s x dec i).green) :
    ∃ e ∈ (mPruneOf nba s x dec i).slice, e.r = r ∧ e.s.Nonempty := by
  have hgi : r ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).green := h
  have hslice := (green_iff_in_slice_and_ranksAtEmpty
    ((mReloc nba s x).comps i).toPreSlice (dec := dec) r).mp hgi |>.1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  exact ⟨e, he, her, prune_keeps_nonempty _ (dec := dec) e he⟩

/-- **Backward coverage of the modular transition**: every tracked state of
    the successor is the `x`-successor of a tracked state of the current
    macro-state (the reverse of `mTransition_tracks`, used by the König
    extraction). -/
lemma mTransition_Qs_subset_image (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (mTransition nba s x dec σs).Qs ⊆ nba.setImage s.Qs x := by
  have hbuf : nba.setImage s.buffer x ⊆ nba.setImage s.Qs x := by
    intro q' hq'
    rw [LTS.mem_setImage] at hq' ⊢
    obtain ⟨q, hq, htr⟩ := hq'
    exact ⟨q, Set.mem_union_left _ hq, htr⟩
  have hcomp : ∀ i : Fin σ.m, nba.setImage ((s.comps i).Qt) x ⊆ nba.setImage s.Qs x := by
    intro i q' hq'
    rw [LTS.mem_setImage] at hq' ⊢
    obtain ⟨q, hq, htr⟩ := hq'
    exact ⟨q, Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hq⟩), htr⟩
  have hstep : ∀ i : Fin σ.m, ((mStep nba s x).comps i).Qt ⊆ nba.setImage s.Qs x := by
    intro i
    unfold mStep
    rw [MComponent.step_Qt]
    exact hcomp i
  intro q' hq'
  rw [MacroState.mem_Qs] at hq'
  rcases hq' with hb | hcomp'
  · have hb' : q' ∈ Relocate.Bcircle σ (mStep nba s x).comps (mStep nba s x).buffer := hb
    rw [Relocate.Bcircle, Set.mem_union] at hb'
    rcases hb' with hbt | hwu
    · exact hbuf hbt.1
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hwu.1
      exact hstep i hi.1
  · obtain ⟨i, hi⟩ := hcomp'
    have h1 := finalComp_Qt_subset nba s x dec σs i hi
    have h2 : q' ∈ ((mStep nba s x).comps i).Qt
        ∪ Relocate.Wall σ (mStep nba s x).comps (mStep nba s x).buffer := by
      have h := h1
      change q' ∈ ((mStep nba s x).relocatedComp i).Qt at h
      rw [StepState.relocatedComp_Qt] at h
      exact h.1
    rw [Set.mem_union] at h2
    rcases h2 with hs | hw
    · exact hstep i hs
    · rw [Relocate.Wall, Set.mem_union] at hw
      rcases hw with hw0 | hwi
      · exact hbuf hw0.1
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwi
        exact hstep j hj.1

/-- Every modular priority is positive. -/
lemma mPrio_pos (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : 0 < mPrio nba s x dec := by
  unfold mPrio
  dsimp only
  by_cases hg : mK nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]; omega
  · rw [ite_eq_right hg]; omega

/-- **`mK` is at least `k` from the emitted priority:** if `2k+2 ≤ mPrio`
    then `k ≤ mK`.  The `+2` is the faithful green offset at the dominating
    rank; the red branch is `2·mK + 1`, which is even stronger. -/
lemma le_mK_of_mPrio_ge (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ}
    (h : 2 * k + 2 ≤ mPrio nba s x dec) : k ≤ mK nba s x dec := by
  unfold mPrio at h
  dsimp only at h
  by_cases hg : mK nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg] at h; omega
  · rw [ite_eq_right hg] at h; omega


end MacroState

/-- Membership in `pruneA (ps ++ [⟨∅, r⟩])`: the old signal ranks plus `r`. -/
lemma mem_pruneA_snoc_empty (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r) (x : ℕ) :
    x ∈ pruneA (ps ++ [⟨∅, r⟩]) ↔ x ∈ pruneA ps ∨ x = r := by
  have hgreen := (prune_snoc_empty_slice_green ps r hbig).2
  have hred := mem_pruneR_snoc_empty ps r hbig x
  rw [mem_pruneA, mem_pruneA, hgreen]
  constructor
  · rintro (hg | hr)
    · exact Or.inl (Or.inl hg)
    · rcases hred.mp hr with hr | rfl
      · exact Or.inl (Or.inr hr)
      · exact Or.inr rfl
  · rintro ((hg | hr) | rfl)
    · exact Or.inl hg
    · exact Or.inr (hred.mpr (Or.inl hr))
    · exact Or.inr (hred.mpr (Or.inr rfl))

/-- **Dominating rank of `prune (ps ++ [⟨∅, r⟩])`**: unchanged when the input
    already had a genuine event (`domRank` below the `2|Q|+1` sentinel). -/
lemma prune_snoc_empty_domRank (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r)
    (hnd : (prune ps).domRank < 2 * Fintype.card Q + 1) :
    (prune (ps ++ [⟨∅, r⟩])).domRank = (prune ps).domRank := by
  set d : ℕ := 2 * Fintype.card Q + 1 with hd
  rw [show (prune (ps ++ [⟨∅, r⟩])).domRank =
      (pruneA (ps ++ [⟨∅, r⟩])).minD d from prune_domRank' _,
    show (prune ps).domRank = (pruneA ps).minD d from prune_domRank' _]
  have hmem := mem_pruneA_snoc_empty ps r hbig
  have hnd' : (pruneA ps).minD d < d := by
    rw [← prune_domRank' ps]; exact hnd
  have hAne : pruneA ps ≠ [] := by
    intro hnil
    rw [hnil] at hnd'
    simp [List.minD] at hnd'
  have hltA : ∀ x ∈ pruneA ps, x < r := by
    intro x hx
    have hx' : x ∈ (prune ps).green ∪ (prune ps).red := (mem_pruneA ps x).mp hx
    rcases hx' with hg | hr
    · rw [prune_green, Set.mem_ofPred_eq] at hg
      rw [List.mem_filter] at hg
      exact prune_slice_ranks_lt ps r hbig x hg.1
    · rw [prune_red, Set.mem_ofPred_eq] at hr
      rw [List.mem_filter] at hr
      have hx2 := pruneWalk_imgAlphaHat_subset ps none [] ⟨[], [], []⟩ x hr.1
      rcases hx2 with hx2 | hx2
      · simp at hx2
      · obtain ⟨e', he', hxe⟩ := List.mem_map.mp hx2
        rw [← hxe]
        exact hbig e' he'
  have hmod_ne : pruneA (ps ++ [⟨∅, r⟩]) ≠ [] := by
    intro hnil
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hAne
    have : a ∈ pruneA (ps ++ [⟨∅, r⟩]) := (hmem a).mpr (Or.inl ha)
    rw [hnil] at this
    exact absurd this (by simp)
  apply le_antisymm
  · have hm := minD_mem_of_ne_nil (d := d) hAne
    exact List.minD_le_of_mem d _ _ ((hmem _).mpr (Or.inl hm))
  · have hm' := minD_mem_of_ne_nil (d := d) hmod_ne
    rcases (hmem _).mp hm' with hbase | hr
    · exact List.minD_le_of_mem d _ _ hbase
    · rw [hr]
      obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hAne
      exact le_of_lt (lt_of_le_of_lt (List.minD_le_of_mem d _ _ ha0) (hltA a0 ha0))

/-! ## The `MacroState.single` bridge (M3c(3))

For the one-tuple setup (`MacroState.single`, `prt 0 = univ`, empty buffer) the
modular transition reproduces the basic pipeline
`step → prune → merge → normalize` (`macroTransition`).  This section proves
the correspondence brick by brick: first `MComponent.step` against the base
`step` (opt:216, det:389–400), then `relocate` (no-op here), then the
per-tuple pipeline against `prune`/`mergeSlice`/`normalize`. -/

variable {Symbol : Type*}


namespace MacroState

/-- **The modular run is time-shift invariant:** after `N` steps, the remaining
    run is the run from the current macro-state on the dropped word. -/
lemma mRun_shift (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (N : ℕ) :
    ∀ t, mRun nba σs dec s0 w (N + t)
      = mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show N + (t + 1) = (N + t) + 1 from by omega, mRun_succ, ih, mRun_succ,
      ωSequence.drop]
    congr 1
    exact congrArg w (Nat.add_comm N t)

/-- **The dominating rank is time-shift invariant.** -/
lemma mK_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mK nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mK nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

/-- **The global red signal is time-shift invariant.** -/
lemma mRed_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mRed nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mRed nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

/-- **The global event set is time-shift invariant.** -/
lemma mEvents_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mEvents nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mEvents nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

/-- **The emitted priority is time-shift invariant.** -/
lemma mPrio_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mPrio nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mPrio nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

end MacroState


/-- **The final tuple (Layer 1):** under SCC preservation, an NBA run
    eventually stays inside one tuple's tracked set `Qt`. -/
theorem mRun_final_tuple (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hSCC : SCCPreserving nba σ) {u : ℕ → Q} {w : ωSequence Symbol}
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N,
      u n ∈ ((MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).comps i).Qt := by
  obtain ⟨N, i, hN⟩ := eventually_mem_prt_of_scc nba σ hSCC u fun n => ⟨w n, hrun n⟩
  exact ⟨N, i, fun n hn => (mRun_tracks nba σ σs dec hstart hrun).2 n i (hN n hn)⟩

/-- **The final responsibility part (Layer 1):** under SCC preservation, an NBA
    run is eventually contained in one responsibility set `prt i`.  This is the
    eventual `hprt` form of `mRun_final_tuple`. -/
theorem mRun_final_prt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Finite Q]
    (hSCC : SCCPreserving nba σ) {u : ℕ → Q} {w : ωSequence Symbol}
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N, u n ∈ σ.prt i :=
  eventually_mem_prt_of_scc nba σ hSCC u fun n => ⟨w n, hrun n⟩

/-- **A non-empty path starts with an edge.** -/
theorem path_exists_hom_of_length_ne_zero {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (h : p.length ≠ 0) :
    ∃ c : V, Nonempty (Quiver.Hom a c) ∧ Nonempty (Quiver.Path c b) := by
  revert h
  induction p with
  | nil => intro h; exact absurd rfl h
  | cons p e ih =>
    intro h
    by_cases hp : p.length = 0
    · cases p with
      | nil => exact ⟨_, ⟨e⟩, ⟨Quiver.Path.nil⟩⟩
      | cons _ _ => simp only [Quiver.Path.length_cons] at hp; omega
    · obtain ⟨d, hd, hpath⟩ := ih hp
      exact ⟨d, hd, ⟨hpath.some.cons e⟩⟩

/-- **A state in a non-trivial strongly connected component has an outgoing edge
    staying in the component.**  If `u ≠ v` are in the same SCC, the paths
    `u →* v` and `v →* u` make `u` lie on a cycle; splitting the first path at
    its first edge gives a successor `w` that reaches back to `u`. -/
theorem exists_hom_same_scc_of_ne {V : Type*} [Quiver V] {u v : V}
    (h : (u : Quiver.StronglyConnectedComponent V)
      = (v : Quiver.StronglyConnectedComponent V)) (hne : u ≠ v) :
    ∃ w : V, Nonempty (Quiver.Hom u w) ∧
      (w : Quiver.StronglyConnectedComponent V) =
        (u : Quiver.StronglyConnectedComponent V) := by
  obtain ⟨hu, hv⟩ := (Quiver.StronglyConnectedComponent.eq u v).1 h
  obtain ⟨p⟩ := hu
  have hlen : p.length ≠ 0 := by
    intro hp
    cases p with
    | nil => exact hne rfl
    | cons _ _ => simp only [Quiver.Path.length_cons] at hp; omega
  obtain ⟨w, hedge, hpath⟩ := path_exists_hom_of_length_ne_zero p hlen
  refine ⟨w, hedge, ?_⟩
  exact (Quiver.StronglyConnectedComponent.eq w u).2
    ⟨⟨hpath.some.comp hv.some⟩, ⟨Quiver.Hom.toPath hedge.some⟩⟩

/-- **Not-red means carried:** if a rank `r` of tuple `i`'s relocated component
    is not red at step `n`, then the rank-`r` set is a non-empty survivor in the
    pruned slice.  So `r ∉ red_i` eventually (the `TailComplete` conjunct) says
    the rank-`r` lineage is carried. -/
lemma not_red_mem_slice_of_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {r : ℕ} (hr : r ∈ (((mReloc nba s x).comps i).toPreSlice.map (·.r)))
    (h : r ∉ (mPruneOf nba s x dec i).red) :
    r ∈ (mPruneOf nba s x dec i).slice.map (·.r) := by
  by_contra hc
  refine h ((red_iff _ r).mpr ⟨?_, hc⟩)
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hmem := imgAlphaHat_mem_of_mem ((mReloc nba s x).comps i).toPreSlice e he
  rwa [her] at hmem

/-- The good set is non-empty: it contains the rank-`k` set. -/
lemma mGoodSet_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k)
    (hne : ∀ j, (((mRun nba σs dec (mInit nba σ) w t).comps i).sets j).Nonempty) :
    (mGoodSet nba σ σs dec w t i k hk).Nonempty := by
  obtain ⟨q, hq⟩ := hne (mRankIdx nba σ σs dec w t i k hk)
  exact ⟨q, mRankIdx nba σ σs dec w t i k hk,
    fun l hl => mGoodLeft_lt nba σ σs dec w t i k hk hl, le_rfl, hq⟩

/-- **The successor ranks are globally dense:** `finalComp`'s ranks, over all
    tuples, are exactly `0..poolSize-1` (since `finalComp.rank = rankShift
    allRanks` is a bijection and `rank_disjoint` keeps them distinct). -/
lemma finalComp_ranks_globally_dense [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    {v : ℕ} (hv : v < mPool nba s x dec σs) :
    ∃ (i : Fin σ.m) (j : Fin (finalComp nba s x dec σs i).arity),
      ((finalComp nba s x dec σs i).rank j).val = v := by
  classical
  have hnod : (allRanks nba s x dec σs).Nodup := allRanks_nodup nba s x dec σs
  obtain ⟨r, hr, hrv⟩ := rankShift_surj hnod v hv
  rw [allRanks, List.mem_flatten] at hr
  obtain ⟨l, hl, hrl⟩ := hr
  rw [List.mem_ofFn] at hl
  obtain ⟨i, rfl⟩ := hl
  rw [List.mem_map] at hrl
  obtain ⟨e, he, her⟩ := hrl
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  refine ⟨i, ⟨j, hj⟩, ?_⟩
  change rankShift (allRanks nba s x dec σs)
    ((mergedSlices nba s x dec σs i).get ⟨j, hj⟩).r = v
  rw [List.get_eq_getElem, hje, her]
  exact hrv

/-- **Component ranks are dense/contiguous at every positive time:** for `n > 0`
and every `v < poolSize`, some component of the run has rank `v` (the
normalized ranks are exactly `0 … poolSize-1`).  This is the `mState`-level form
of `finalComp_ranks_globally_dense`, and underlies "ranks below the important
rank are all present". -/
lemma comps_rank_dense [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {n v : ℕ} (hn : 0 < n)
    (hv : v < (mState nba σ σs w n).poolSize) :
    ∃ (i : Fin σ.m) (j : Fin ((mState nba σ σs w n).comps i).arity),
      (((mState nba σ σs w n).comps i).rank j).val = v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv' : v < mPool nba (mState nba σ σs w m) (w m) (ambientDec Q) σs := by
    simpa only [mState, mRun_succ, mTransition] using hv
  obtain ⟨i, j, hj⟩ :=
    finalComp_ranks_globally_dense nba σ σs (ambientDec Q) (mState nba σ σs w m) (w m) hv'
  exact ⟨i, j, by simpa only [mState, mRun_succ, mTransition] using hj⟩

/-- **Modular step left-child rank:** the `MComponent.step` pre-slice entry at
    flat position `finProdFinEquiv (j, 0)` (the left child of position `j`)
    carries the fresh rank `poolSize + offset i + j`. -/
lemma mStep_leftChild_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
        < ((mStep nba s x).comps i).toPreSlice.length),
      (((mStep nba s x).comps i).toPreSlice[
          (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val]'h).r
        = s.poolSize + s.offset i + (j : ℕ) := by
  let p : Fin ((s.comps i).arity * 2) := finProdFinEquiv (j, (0 : Fin 2))
  have hp : p.val < ((mStep nba s x).comps i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length,
      show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl]
    exact p.isLt
  refine ⟨hp, ?_⟩
  rw [toPreSlice_getElem]
  change ((s.comps i).stepRank (s.offset i) s.stepPool _ p).val
    = s.poolSize + s.offset i + (j : ℕ)
  have hsplit : (s.comps i).stepSplit p = (j, (0 : Fin 2)) := by
    simp only [MComponent.stepSplit, p]
    exact Equiv.symm_apply_apply _ _
  simp only [MComponent.stepRank, hsplit]
  simp

/-- **Frozen-zone density of `allRanks`** (see plan). -/
lemma allRanks_dense_below_k [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hk_pool : k ≤ (mState nba σ σs w n).poolSize)
    (hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)) :
    ∀ v < k, v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs := by
  intro v hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let s : MacroState Q σ := mState nba σ σs w (m + 1)
  let x : Symbol := w (m + 1)
  have hvp : v < s.poolSize := lt_of_lt_of_le hv hk_pool
  obtain ⟨i, j, hvj⟩ := finalComp_ranks_globally_dense nba σ σs (ambientDec Q)
    (mState nba σ σs w m) (w m) (v := v) (by
      simpa only [s, mState, mRun_succ, mTransition] using hvp)
  have hvj' : ((s.comps i).rank j).val = v := hvj
  obtain ⟨hstep, hrank⟩ := mStep_rightChild_rank nba σ s x i j
  let pp : Fin ((mStep nba s x).comps i).toPreSlice.length :=
    ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val, hstep⟩
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)
  have hr : v ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) := by
    rw [mReloc_toPreSlice, List.map_append]
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨F (((mStep nba s x).comps i).toPreSlice.get pp),
      List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, ?_⟩
    show (F (((mStep nba s x).comps i).toPreSlice.get pp)).r = v
    change (((mStep nba s x).comps i).toPreSlice.get pp).r = v
    rw [List.get_eq_getElem, hrank]; exact hvj'
  have hvred : v ∉ (mPruneOf nba s x (ambientDec Q) i).red := by
    intro hred
    exact (hno v hv) (Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩))
  have hsl : v ∈ (mPruneOf nba s x (ambientDec Q) i).slice.map (·.r) :=
    not_red_mem_slice_of_rank nba σ s x (ambientDec Q) i hr hvred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl
  obtain ⟨sl, hsl_slice, hsl_e⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (mPruneOf nba s x (ambientDec Q) i).slice.length := ⟨sl, hsl_slice⟩
  have hsl_r : ((mPruneOf nba s x (ambientDec Q) i).slice[sl]'hsl_slice).r = v := by
    rw [hsl_e]; exact her
  have hpos : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨_, he⟩
  let σg := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hpos
  have hvk : v < mK nba s x (ambientDec Q) := lt_of_lt_of_le hv hk_le
  have hmerged : (mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice σg
      ⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩).r = v :=
    mergedEntry_rank_of_lt_k (sl := slF) σg hsl_r hvk
  have hms := mergedSlices_pos nba s x (ambientDec Q) σs i hpos
  have hmm : v ∈ (mergedSlices nba s x (ambientDec Q) σs i).map (·.r) := by
    rw [hms]
    refine List.mem_map.mpr ⟨_, ?_, hmerged⟩
    rw [mergeSlice_eq]
    exact List.mem_ofFn.mpr ⟨⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩, rfl⟩
  rw [allRanks, List.mem_flatten]
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hmm⟩

/-- **Per-step profile monotonicity from a `StepRegime`.**  Case-splits on
    `Snew = ∅` (`profileLEk_finalComp`) vs `Snew ≠ ∅` (`hstep_mono_general`).
    The conclusion is exactly the `hstep_mono` shape consumed by `hmono`. -/
lemma hstep_mono_of_regime (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n K : ℕ) (d : StepRegime nba σ σs w i n K) :
    ∀ p : Fin ((mState nba σ σs w n).comps i).arity,
      u (n + 1) ∈ MComponent.reducedSucc nba ((mState nba σ σs w n).comps i) p (w n) →
      profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (n + 1))
        (RankTuple.rankProfile ((mState nba σ σs w n).comps i).toRankTupleLocal p) := by
  intro p hp
  have hq2 : u (n + 1) ∈ ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs
      i).toRankTupleLocal).Qt := by
    rw [MComponent.toRankTupleLocal_Qt]
    have h := (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 (n + 1) i (hprt (n + 1))
    rwa [mRun_succ] at h
  obtain ⟨hquiet, hdensity⟩ :=
    hquiet_hdensity_of_domRank nba ((mState nba σ σs w n).comps i) d.hpos d.hne (w n) K
      d.hdom d.hk_arity
  rcases Set.eq_empty_or_nonempty
    (Relocate.Snew σ (mStep nba (mState nba σ σs w n) (w n)).comps
      (nba.setImage (mState nba σ σs w n).buffer (w n)) i) with hSnew | hneed
  · have hq_qt : u (n + 1) ∈ (hcomp nba
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) (w n)
        (settledSpecLocal nba (mState nba σ σs w n) (w n) σs i d.hpos d.hne d.hsub hSnew
          d.hbig d.hlen d.ks d.hκ d.hmono d.hρ)).Qt :=
      reducedSucc_subset_hcomp_Qt nba
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) (w n) _ p
        (reducedSucc_toComponentLocal nba ((mState nba σ σs w n).comps i) d.hpos d.hne p
          (w n) ▸ hp)
    have h := profileLEk_finalComp nba (mState nba σ σs w n) (w n) σs i d.hpos d.hne d.hsub
      hSnew d.hbig d.hlen d.ks d.hκ d.hmono d.hρ K d.hdom d.hkt hquiet hdensity d.hne'
      p (u (n + 1)) hp hq_qt hq2
    rw [← profileAt_succ_eq_finalComp nba σ σs (ambientDec Q) w u i hstart hrun hprt n] at h
    have hR : Soundness.rankProfile
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) p
        = RankTuple.rankProfile ((mState nba σ σs w n).comps i).toRankTupleLocal p :=
      Soundness.rankProfile_eq
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) p
    rw [hR] at h
    exact h
  · exact hstep_mono_general nba σ σs w u i hstart hrun hprt n d.hpos d.hne d.hsub hneed
      d.hbig d.hlen d.hprefix d.ks d.hκ d.hmono d.hρ K d.hdom d.hk_arity d.hkt d.hne' p hp

/-- **Modular `hmono` from per-step `StepRegime` data.**  Feeds
    `hstep_mono_of_regime` into `MacroState.hmono`: the run's rank-profile at any
    later time is `profileLEk K`-dominated by its profile at `N`. -/
theorem hmono_general (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (N K : ℕ)
    (hd : ∀ n, StepRegime nba σ σs w i n K) :
    ∀ m, profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (N + m))
      (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt N) := by
  refine MacroState.hmono nba σ σs (ambientDec Q) w u i hstart hrun hprt K N ?_
  intro n p hp
  exact hstep_mono_of_regime nba σ σs w u i hstart hrun hprt n K (hd n) p hp

/-- Every set of a run component is nonempty (the modular pipeline only keeps
    nonempty entries; for `n ≥ 1` this is `finalComp_sets_nonempty`). -/
lemma mState_comps_sets_nonempty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) (n : ℕ) (hn : 0 < n)
    (j : Fin ((mState nba σ σs w n).comps i).arity) :
    (((mState nba σ σs w n).comps i).sets j).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact finalComp_sets_nonempty nba (mState nba σ σs w m) (w m) (ambientDec Q) σs i j

/-- **`StepRegime.hsub` from the closed-SCC condition:** every stepped entry's set
    lies in `mStep`'s `Qt ⊆ prt i`, while `Wi = Qt \ prt i`. -/
lemma mStep_hsub_of_closed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i) :
    ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ := by
  have hQt_sub := mStep_Qt_subset_prt nba σ i s x hclosed
  intro e he q hq
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  have hq_Qt : q ∈ ((mStep nba s x).comps i).Qt := by
    rw [← toPreSlice_Qt ((mStep nba s x).comps i)]
    refine Set.mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
    rw [List.get_eq_getElem, hje]
    exact hq
  rw [Relocate.Wi, Set.mem_compl_iff, Set.mem_sdiff]
  exact fun h => h.2 (hQt_sub hq_Qt)

/-- **`StepRegime.hpos`:** a tracked run state (`hprt`) makes the component
    nonempty, hence its arity is positive. -/
lemma mState_comps_arity_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    0 < ((mState nba σ σs w n).comps i).arity :=
  MComponent.arity_pos_of_Qt_nonempty (c := (mState nba σ σs w n).comps i)
    ⟨u n, (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 n i (hprt n)⟩

/-- **`StepRegime.hne'`:** with totality, the pruned step slice of the local view
    is nonempty. -/
lemma stepRegime_hne' (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    0 < (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponentLocal hpos hne) x)
      (dec := ambientDec Q)).slice.length :=
  LeanNbadet.Determinize.Exec.prune_step_slice_nonempty nba htotal _ x (ambientDec Q)

/-- **`StepRegime.hprefix`:** the same for the relabelled global view (length is
    preserved by `List.map`). -/
lemma stepRegime_hprefix (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    0 < (List.map (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice).length := by
  rw [List.length_map]
  exact LeanNbadet.Determinize.Exec.prune_step_slice_nonempty nba htotal _ x (ambientDec Q)

/-- **`StepRegime.hlen`:** the pruned merged slice is nonempty, else `finalComp`
    would have arity `0` (`mergedSlices` falls back to `[]`) and could not track
    the run's successor. -/
lemma stepRegime_hlen (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    0 < (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).slice.length := by
  have hq2 : u (n + 1) ∈
      ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs
        i).toRankTupleLocal).Qt := by
    rw [MComponent.toRankTupleLocal_Qt]
    have h := (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 (n + 1) i (hprt (n + 1))
    rwa [mRun_succ] at h
  by_contra h
  rw [MComponent.toRankTupleLocal_Qt, MComponent.mem_Qt] at hq2
  obtain ⟨j, _⟩ := hq2
  have har : (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity = 0 := by
    simp [finalComp, mergedSlices, h]
  rw [har] at j
  exact Fin.elim0 j

/-- **`StepRegime.hbig`:** every relabelled base-step rank is below Snew's fresh
    rank `stepPool + i`.  Base step ranks are `< poolSize + arity`
    (`step_ranks_lt`); `φ` adds `offset i` only to ranks `≥ poolSize`, and
    `offset i + arity ≤ totalArity`, so they stay `≤ poolSize + totalArity`. -/
lemma stepRegime_hbig (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty) :
    ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
      e.r < (mStep nba s x).poolSize + i := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  rw [PreEntry.relabel_r]
  have hlt : e.r < s.poolSize + (s.comps i).arity :=
    step_ranks_lt nba ((s.comps i).toComponent hpos hne) x e he
  have hoff := s.offset_add_arity_le_total i
  change (if s.poolSize ≤ e.r then e.r + s.offset i else e.r) < s.poolSize + s.totalArity + i
  split_ifs with h
  · omega
  · omega

/-- **`StepRegime` constructor (for `n ≥ 1`).**  All structural fields are
    discharged from the closed-SCC condition + totality; the cut-design fields
    (`ks`, `hκ`, `hmono`, `hρ`, `hdom`, `hk_arity`, `hkt`) are supplied by the
    terminal-regime event argument, exactly as the base takes `k` and
    `hdomrank_ge_k` as hypotheses. -/
noncomputable def stepRegimeOf (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n K : ℕ) (hn : 0 < n)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (ks : ℕ)
    (hκ : (fun r => if (mState nba σ σs w n).poolSize ≤ r
        then r + (mState nba σ σs w n).offset i else r) ks
        = mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hmono : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
        a < b → (fun r => if (mState nba σ σs w n).poolSize ≤ r
          then r + (mState nba σ σs w n).offset i else r) a
          < (fun r => if (mState nba σ σs w n).poolSize ≤ r
            then r + (mState nba σ σs w n).offset i else r) b)
    (hρ : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
        a < b → localDenseRelabel (((mState nba σ σs w n).comps i).toComponent
          (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) a
          < localDenseRelabel (((mState nba σ σs w n).comps i).toComponent
          (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) b)
    (hdom : K ≤ (prune (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponentLocal
        (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
        (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).domRank)
    (hk_arity : K ≤ (((mState nba σ σs w n).comps i).toComponentLocal
        (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
        (mState_comps_sets_nonempty nba σ σs w i n hn)).arity)
    (hkt : K ≤ localDenseRelabel (((mState nba σ σs w n).comps i).toComponent
        (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
        (mState_comps_sets_nonempty nba σ σs w i n hn)) ks) :
    StepRegime nba σ σs w i n K :=
  { hpos := mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n
    hne := fun j => mState_comps_sets_nonempty nba σ σs w i n hn j
    hsub := mStep_hsub_of_closed nba σ i (mState nba σ σs w n) (w n) hclosed
    hbig := stepRegime_hbig nba σ i (mState nba σ σs w n) (w n)
      (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
      (fun j => mState_comps_sets_nonempty nba σ σs w i n hn j)
    hlen := stepRegime_hlen nba σ σs w u i hstart hrun hprt n
    hprefix := stepRegime_hprefix nba σ i (mState nba σ σs w n) (w n)
      (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
      (fun j => mState_comps_sets_nonempty nba σ σs w i n hn j) htotal
    ks := ks
    hκ := hκ
    hmono := hmono
    hρ := hρ
    hdom := hdom
    hk_arity := hk_arity
    hkt := hkt
    hne' := stepRegime_hne' nba σ i (mState nba σ σs w n) (w n)
      (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
      (fun j => mState_comps_sets_nonempty nba σ σs w i n hn j) htotal }

/-- **Modular `hmono` from `N`.**  Like `MacroState.hmono`, but the per-step
    monotonicity is only required for `n ≥ N` (so `StepRegime`-style data valid
    from the settling time `N` suffices). -/
theorem hmono_from (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (N K : ℕ)
    (hstep : ∀ n, N ≤ n → ∀ p : Fin ((mState nba σ σs w n).comps i).arity,
        u (n + 1) ∈ MComponent.reducedSucc nba ((mState nba σ σs w n).comps i) p (w n) →
        profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (n + 1))
          (RankTuple.rankProfile ((mState nba σ σs w n).comps i).toRankTupleLocal p)) :
    ∀ m, profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (N + m))
      (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt N) := by
  intro m
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    exact profileLEk_trans K
      (MacroState.hmono_step nba σ σs (ambientDec Q) w u i hstart hrun hprt K (N + m)
        (hstep (N + m) (by omega))) ih

/-- **`mK` is the minimum event** when the event set is nonempty (so it is a
    green or red rank of some tuple's prune). -/
lemma mK_mem_mEvents (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : (mEvents nba s x dec).Nonempty) :
    mK nba s x dec ∈ mEvents nba s x dec := by
  unfold mK
  rw [dite_eq_left h]
  exact Nat.sInf_mem h

/-- **Green step of `TailSound`:** if the minimum event `mK` equals `k` and `k`
    is not red, then `k` is green (the event set is nonempty).  Generalizes the
    `hgen` step of `tailSound_single`. -/
lemma mem_mGreen_of_mK_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {k : ℕ} (hmk : mK nba s x dec = k) (hred : k ∉ mRed nba s x dec)
    (hev : (mEvents nba s x dec).Nonempty) :
    k ∈ mGreen nba s x dec := by
  have hmem : k ∈ mEvents nba s x dec := by
    rw [← hmk]; exact mK_mem_mEvents nba σ s x dec hev
  rw [mEvents, Set.mem_union] at hmem
  rcases hmem with hg | hr
  · exact hg
  · exact absurd hr hred

/-- Every state of a tracked component at time `t` is reachable from an NBA
    start state, with a buffer-aware reverse run-DAG argument. -/
lemma mReachFromStart_of_Qs [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) (t : ℕ)
    {q : Q} {i : Fin σ.m}
    {j : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity}
    (hq : q ∈ ((mRun nba σs dec (mInit nba σ) w t).comps i).sets j) :
    ∃ p ∈ nba.start, ∃ qs : ℕ → Q, qs 0 = p ∧ qs t = q ∧
      ∀ r < t, nba.Tr (qs r) (w r) (qs (r + 1)) := by
  classical
  let G : ℕ → Set Q := fun r => (mRun nba σs dec (mInit nba σ) w r).Qs
  let RR : ℕ → Q → Q → Prop := fun r p q' => nba.Tr p (w r) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    exact exists_predecessor_mRun_of_mem_Qs_next nba σ σs dec w r
      (by simpa only [G] using hq')
  have hqG : q ∈ G t := by
    dsimp only [G]
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hq⟩⟩)
  obtain ⟨pf, hpf0, hpft, hpfIP⟩ := ancestor G RR hR t q hqG 0 (by omega)
  refine ⟨pf 0, ?_, pf, rfl, hpft, ?_⟩
  · have h0 : G 0 = nba.start := by
      dsimp only [G]
      rw [mRun_zero, mInit_Qs]
    rw [← h0]
    exact hpf0
  · intro r hr
    simpa only [Nat.zero_add] using hpfIP.step r (by omega) hr


namespace Soundness

/-- **Shifted profile stabilization:** `profile_stabilizes` when the per-step
    monotonicity only holds from `M` on.  The stabilized index is returned in the
    original time coordinate. -/
lemma profile_stabilizes_of_eventually (profiles : ℕ → List ℕ) (k M bound : ℕ)
    (hmono : ∀ n, M ≤ n → profileLEk k (profiles (n + 1)) (profiles n))
    (hbounded : ∀ n, (kcut k (profiles n)).length ≤ bound ∧
      ∀ r ∈ kcut k (profiles n), r ≤ bound + k) :
    ∃ i₀, ∀ n ≥ i₀, profileEqk k (profiles n) (profiles (n + 1)) := by
  obtain ⟨i₀, hstab⟩ := profile_stabilizes (fun t => profiles (M + t)) k bound
    (fun t => hmono (M + t) (by omega)) (fun t => hbounded (M + t))
  refine ⟨M + i₀, fun n hn => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = M + t := ⟨n - M, by omega⟩
  exact hstab t (by omega)

/-! ### Append/Lex helpers for the ≥k parent case -/

end Soundness



namespace MacroState

variable [Fintype Q]

/-- **Parity of the modular priority** (opt:241–244, the acceptance-relevant
    statement): the priority is even exactly when the global dominating rank
    `k` is green. -/
lemma mPrio_even_iff (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    Even (mPrio nba s x dec) ↔ mK nba s x dec ∈ mGreen nba s x dec := by
  unfold mPrio
  dsimp only
  by_cases hg : mK nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]
    exact ⟨fun _ => hg, fun _ => ⟨mK nba s x dec + 1, by omega⟩⟩
  · rw [ite_eq_right hg]
    refine ⟨fun he => absurd he ?_, fun h => absurd h hg⟩
    obtain ⟨m, hm⟩ := he
    have hge : 1 ≤ max 1 (mK nba s x dec) := Nat.le_max_left 1 _
    omega

/-- The modular priority when `k` is green: `2k+2`. -/
lemma mPrio_eq_of_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : mK nba s x dec ∈ mGreen nba s x dec) :
    mPrio nba s x dec = 2 * mK nba s x dec + 2 := by
  unfold mPrio
  dsimp only
  rw [ite_eq_left h]

/-- A red rank of a component's prune is the rank of one of its positions. -/
lemma mPrune_red_rank_of (c : MComponent Q ps)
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
lemma mPrune_green_rank_of (c : MComponent Q ps)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (MComponent.mPrune c).green) : ∃ k : Fin c.arity, (c.rank k).val = r := by
  have hmem : r ∈ c.toPreSlice.map (·.r) := by
    rw [MComponent.mPrune, prune_green, Set.mem_ofPred_eq] at hr
    exact prune_slice_ranks_subset c.toPreSlice r (List.mem_filter.mp hr).1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- **Cross-tuple green/red disjointness** (general σ): a rank red in tuple `i`
    is never green in a different tuple `j`, because both would be ranks of
    positions in the two relocated components, whose rank sets are disjoint. -/
lemma mPruneOf_not_green_of_red_of_ne (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) {i j : Fin σ.m} (hij : i ≠ j)
    {r : ℕ} (hred : r ∈ (mPruneOf nba s x dec i).red) :
    r ∉ (mPruneOf nba s x dec j).green := by
  intro hgreen
  obtain ⟨a, ha⟩ := mPrune_red_rank_of ((mReloc nba s x).comps i) hred
  obtain ⟨b, hb⟩ := mPrune_green_rank_of ((mReloc nba s x).comps j) hgreen
  have heq : ((mReloc nba s x).comps i).rank a = ((mReloc nba s x).comps j).rank b := by
    apply Fin.ext
    omega
  exact (Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint i j hij))
    (Set.mem_range.mpr ⟨a, heq⟩) (Set.mem_range.mpr ⟨b, rfl⟩)

/-- **Per-tuple green/red disjointness** (general σ): a rank cannot be both
    green and red in the same tuple's prune (the relocated component's
    pre-slice). -/
lemma mPruneOf_not_mem_green_of_mem_red (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {r : ℕ}
    (h : r ∈ (mPruneOf nba s x dec i).red) :
    r ∉ (mPruneOf nba s x dec i).green :=
  not_mem_green_of_mem_red ((mReloc nba s x).comps i).toPreSlice h

/-- The global dominating rank is at most any event rank (it is the infimum of
    the event set). -/
lemma mK_le_of_mem_events (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : r ∈ mEvents nba s x dec) :
    mK nba s x dec ≤ r := by
  unfold mK
  rw [dite_eq_left ⟨r, h⟩]
  exact Nat.sInf_le h

/-- The global dominating rank is at most tuple `i`'s own dominating rank
    (a genuine event, i.e. the `A ≠ ∅` regime). -/
lemma mK_le_mPruneOf_domRank (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hA : pruneA ((mReloc nba s x).comps i).toPreSlice ≠ []) :
    mK nba s x dec ≤ (mPruneOf nba s x dec i).domRank := by
  apply mK_le_of_mem_events
  rw [mEvents, Set.mem_union, mGreen, mRed]
  have hmem : (mPruneOf nba s x dec i).domRank
      ∈ (mPruneOf nba s x dec i).green ∪ (mPruneOf nba s x dec i).red := by
    have h1 : (mPruneOf nba s x dec i).domRank
        ∈ pruneA ((mReloc nba s x).comps i).toPreSlice := by
      rw [show (mPruneOf nba s x dec i).domRank
          = (pruneA ((mReloc nba s x).comps i).toPreSlice).minD (2 * Fintype.card Q + 1)
          from prune_domRank' _]
      exact minD_mem_of_ne_nil hA
    exact (mem_pruneA ((mReloc nba s x).comps i).toPreSlice _).mp h1
  rcases hmem with hg | hr
  · left; rw [Set.mem_iUnion]; exact ⟨i, hg⟩
  · right; rw [Set.mem_iUnion]; exact ⟨i, hr⟩

/-- An event rank below `k` yields a priority at most `2k+2` (so it can never
    be the even min-i.o. witness `2r+2` with `r > k`). -/
lemma mPrio_le_two_mul_add_two_of_mem_events (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {r : ℕ} (h : r ∈ mEvents nba s x dec) :
    mPrio nba s x dec ≤ 2 * r + 2 := by
  have hk := mK_le_of_mem_events nba s x dec h
  have hm : max 1 (mK nba s x dec) ≤ max 1 r := max_le_max_left _ hk
  have hr : max 1 r ≤ r + 1 := by omega
  unfold mPrio
  dsimp only
  by_cases hg : mK nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]
    omega
  · rw [ite_eq_right hg]
    omega

/-- The modular priority when `k` is not green: `2k+1` (odd). -/
lemma mPrio_eq_of_not_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : mK nba s x dec ∉ mGreen nba s x dec) :
    mPrio nba s x dec = 2 * mK nba s x dec + 1 := by
  unfold mPrio
  dsimp only
  rw [ite_eq_right h]

end MacroState


/-- Frequent existence over a finite index set yields a frequently-occurring
    index (finite pigeonhole, index version). -/
private lemma exists_frequently_of_frequently_exists_finset {ι : Type*} (s : Finset ι)
    {p : ι → ℕ → Prop} (h : ∃ᶠ n in atTop, ∃ i ∈ s, p i n) :
    ∃ i ∈ s, ∃ᶠ n in atTop, p i n := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨n, hn⟩ := h.exists
    simp at hn
  | insert a t _ ih =>
    have h' : ∃ᶠ n in atTop, p a n ∨ (∃ i ∈ t, p i n) :=
      h.mono fun n hn => by
        obtain ⟨i, hi, hpi⟩ := hn
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact Or.inl hpi
        · exact Or.inr ⟨i, hit, hpi⟩
    rcases Filter.frequently_or_distrib.mp h' with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hi, hf⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hf⟩

/-- **The modular transition preserves `Qs`-nonemptiness**: any state of `s.Qs`
    has a successor (totality) which is tracked in the successor's tuples or
    buffer (`mTransition_tracks`). -/
lemma mTransition_Qs_nonempty (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (h : s.Qs.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (mTransition nba s x dec σs).Qs.Nonempty := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', htr⟩ := htotal q x
  have ht := mTransition_tracks nba s x dec σs hq htr
  by_cases hU : q' ∈ Relocate.U σ
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
    exact ⟨q', Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, ht.1 j hj⟩)⟩
  · exact ⟨q', Set.mem_union_left _ (ht.2 hU)⟩

/-- **The modular run's `Qs` is always nonempty** (from the nonempty start set
    by the transition invariant). -/
theorem mRun_Qs_nonempty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, ((mRun nba σs dec (mInit nba σ) w n).Qs).Nonempty := by
  intro n
  induction n with
  | zero =>
    have hinit : (mInit nba σ).Qs = nba.start := by
      ext q
      rw [MacroState.mem_Qs]
      constructor
      · rintro (hb | ⟨i, hi⟩)
        · exact hb.1
        · obtain ⟨k, hk⟩ := (MComponent.mem_Qt (c := (mInit nba σ).comps i)).mp hi
          simp only [MacroState.mInit] at hk
          exact hk.1
      · intro hq
        by_cases hU : q ∈ Relocate.U σ
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
          exact Or.inr ⟨i, (MComponent.mem_Qt (c := (mInit nba σ).comps i)).mpr
            ⟨⟨0, by simp only [MacroState.mInit]; omega⟩, by
              simp only [MacroState.mInit]
              exact ⟨hq, hi⟩⟩⟩
        · exact Or.inl ⟨hq, hU⟩
    change (mInit nba σ).Qs.Nonempty
    rw [hinit]
    exact hne
  | succ n ih =>
    rw [MacroState.mRun_succ]
    exact mTransition_Qs_nonempty nba _ (w n) dec σs ih htotal

/-- **Soundness-analysis reduction:** under SCC preservation, `TailSound` reduces
    to the event conjunct (the accepting run supplies tracking via
    `mRun_final_tuple`).  This isolates `Accepts nba w → ∃ i N, TailSound` to
    producing the `mK`/`mGreen` event facts. -/
lemma tailSound_of_event (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hSCC : SCCPreserving nba σ)
    (haccept : ωAcceptor.Accepts nba w)
    (hevent : ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
        k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)) :
    ∃ i : Fin σ.m, ∃ N : ℕ, TailSound nba σ dec σs w i N := by
  obtain ⟨N, i, htrack⟩ := mRun_final_tuple nba σ σs dec hSCC
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n)
  exact ⟨i, N, ⟨⟨Soundness.acceptingRun nba w haccept,
    Soundness.acceptingRun_start nba w haccept,
    fun n => Soundness.acceptingRun_trans nba w haccept n,
    Soundness.acceptingRun_inf_accept nba w haccept, htrack⟩, hevent⟩⟩

/-- **Event-conjunct, first half:** the modular dominating-rank sequence has an
    eventual lower bound `k < rankBound` that it attains infinitely often
    (`exists_smallest_io_of_bounded` on the bounded `mK` sequence). -/
lemma exists_mK_event (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) :
    ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) := by
  have hlt : ∀ n, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec < rankBound Q σ :=
    fun n => Nat.lt_succ_of_le (mK_run_le nba σ σs dec w n)
  obtain ⟨k, hdom, hhits⟩ := LeanNbadet.Determinize.Soundness.exists_smallest_io_of_bounded
    (fun n => mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) (rankBound Q σ) hlt
  refine ⟨k, ?_, (Filter.eventually_atTop).2 hdom, (Filter.frequently_atTop).2 hhits⟩
  obtain ⟨N, hN⟩ := hdom
  exact lt_of_le_of_lt (hN N le_rfl) (hlt N)

/-- **Event conjunct from eventual non-redness.**  Given that the minimum event
    `mK` is eventually not red and the event set is nonempty at its `k`-hits,
    the whole event conjunct follows from `exists_mK_event` and
    `mem_mGreen_of_mK_eq`.  Event nonemptiness is needed only at hits. -/
lemma hEvent_of_eventually_not_mRed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (k : ℕ)
    (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k)
    (hnred : ∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hev : ∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty) :
    ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
        k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) := by
  refine ⟨k, hklt, hdom, hhits, ?_⟩
  refine (hnred.and hev).mono ?_
  rintro n ⟨hnr, hnev⟩ hmk
  exact mem_mGreen_of_mK_eq nba σ _ (w n) dec hmk (hmk ▸ (hnr hmk)) (hnev hmk)

/-- If the emitted priority is `2r+2`, the dominating rank is exactly `r`
    (and green). -/
lemma mK_eq_of_mPrio_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : mPrio nba s x dec = 2 * r + 2) :
    mK nba s x dec = r ∧ mK nba s x dec ∈ mGreen nba s x dec := by
  have heven : Even (mPrio nba s x dec) := ⟨r + 1, by omega⟩
  have hg := (mPrio_even_iff nba s x dec).mp heven
  have h2 := mPrio_eq_of_green nba s x dec hg
  exact ⟨by omega, hg⟩

/-- **Completeness analysis, parity part**: if the modular DPA accepts `w`,
    then the even min-i.o. priority is `2r+2` where the dominating rank `r`
    is globally green infinitely often, and every smaller priority occurs only
    finitely often. -/
theorem exists_green_frequently_of_accepts (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) [Fintype Q] (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hacc : ωAcceptor.Accepts (mDPA nba σ dec σs) w) :
    ∃ r : ℕ,
      (∃ᶠ n in atTop,
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r ∧
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
          ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
        mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) := by
  obtain ⟨e, heven, hefreq, hemin⟩ := hacc
  obtain ⟨R, hR⟩ := heven
  have hRpos : 0 < R := by
    obtain ⟨n, hnprio⟩ := hefreq.exists
    have hpos : 0 < (mDPA nba σ dec σs).prioSeq w n := by
      rw [MacroState.mDPA_prioSeq]
      exact mPrio_pos nba _ (w n) dec
    omega
  let r := R - 1
  have hprio_eq : 2 * r + 2 = 2 * R := by omega
  have hfreq : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 2 := by
    apply hefreq.mono
    intro n hn
    rw [MacroState.mDPA_prioSeq] at hn
    omega
  refine ⟨r, ?_, ?_⟩
  · apply hfreq.mono
    intro n hn
    exact mK_eq_of_mPrio_eq nba σ _ (w n) dec hn
  · intro p hp hf
    apply hemin p (by omega)
    apply hf.mono
    intro n hn
    rwa [← MacroState.mDPA_prioSeq] at hn

/-- If the dominating rank `r` is globally green infinitely often, one tuple
    carries it as a green rank infinitely often (finitely many tuples). -/
lemma exists_tuple_green_frequently (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {r : ℕ}
    (h : ∃ᶠ n in atTop,
      r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) :
    ∃ i : Fin σ.m, ∃ᶠ n in atTop,
      r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green := by
  have h' : ∃ᶠ n in atTop, ∃ i ∈ (Finset.univ : Finset (Fin σ.m)),
      r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green :=
    h.mono fun n hn => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
      exact ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨i, _, hfreq⟩ := exists_frequently_of_frequently_exists_finset _ h'
  exact ⟨i, hfreq⟩

/-- `TailComplete`'s greenness makes the tracked set nonempty at every level of
    its tail. -/
lemma Qs_nonempty_of_tailComplete (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {i : Fin σ.m} {j r : ℕ}
    (hT : TailComplete nba σ dec σs w i j r) :
    ∀ k : ℕ, ((mRun nba σs dec (mInit nba σ) w (j + 1 + k)).Qs).Nonempty :=
  fun k => hT.2.1 (j + 1 + k) (by omega)

/-- **König extraction (completeness-transfer groundwork)**: if every level of
    the tail of the modular run tracks a state, then there is an NBA run along
    that tail whose states stay tracked. -/
theorem exists_tracked_run (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (n0 : ℕ)
    (hne : ∀ i, ((mRun nba σs dec (mInit nba σ) w (n0 + i)).Qs).Nonempty) :
    ∃ u : ℕ → Q, (∀ k, nba.Tr (u k) (w (n0 + k)) (u (k + 1))) ∧
      ∀ k, u k ∈ (mRun nba σs dec (mInit nba σ) w (n0 + k)).Qs := by
  have hR : ∀ i q', q' ∈ (mRun nba σs dec (mInit nba σ) w (n0 + (i + 1))).Qs →
      ∃ q ∈ (mRun nba σs dec (mInit nba σ) w (n0 + i)).Qs,
        nba.Tr q (w (n0 + i)) q' := by
    intro i q' hq'
    have hsub := mTransition_Qs_subset_image nba
      (mRun nba σs dec (mInit nba σ) w (n0 + i)) (w (n0 + i)) dec σs
    have hmem : q' ∈ nba.setImage
        ((mRun nba σs dec (mInit nba σ) w (n0 + i)).Qs) (w (n0 + i)) := by
      apply hsub
      have hidx : n0 + (i + 1) = n0 + i + 1 := by omega
      rw [hidx, MacroState.mRun_succ] at hq'
      exact hq'
    rw [LTS.mem_setImage] at hmem
    obtain ⟨q, hq, htr⟩ := hmem
    exact ⟨q, hq, htr⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite
    (fun i => (mRun nba σs dec (mInit nba σ) w (n0 + i)).Qs)
    (fun i q q' => nba.Tr q (w (n0 + i)) q')
    hne
    (fun _ => (Set.finite_univ (α := Q)).subset (Set.subset_univ _))
    hR
  exact ⟨f, hfR, hfS⟩

/-- The tracked NBA run extracted from a `TailComplete` tail. -/
theorem exists_tracked_run_of_tailComplete (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) [Fintype Q] (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    {i : Fin σ.m} {j r : ℕ} (hT : TailComplete nba σ dec σs w i j r) :
    ∃ u : ℕ → Q, (∀ k, nba.Tr (u k) (w (j + 1 + k)) (u (k + 1))) ∧
      ∀ k, u k ∈ (mRun nba σs dec (mInit nba σ) w (j + 1 + k)).Qs :=
  exists_tracked_run nba σ σs dec w (j + 1)
    (Qs_nonempty_of_tailComplete nba σ σs dec w hT)

/-- **Soundness transfer** (one of the four Layer-2 obligations): eventual
    eventual-always-green dominating rank ⟹ the min-i.o. priority is even. -/
theorem accepts_of_tailSound (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {i : Fin σ.m} {N : ℕ}
    (h : TailSound nba σ dec σs w i N) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w := by
  obtain ⟨⟨u, _hstart, _hrun, _hacc, _htrack⟩, k, hk_lt, hdom, hhits, hgen⟩ := h
  refine ⟨2 * k + 2, ⟨k + 1, by omega⟩, ?_, ?_⟩
  · -- the even priority `2k+2` occurs infinitely often
    have hfreq2 : ∃ᶠ n in atTop,
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k
          ∧ k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec :=
      (hhits.and_eventually hgen).mono (fun n hn => ⟨hn.1, hn.2 hn.1⟩)
    refine hfreq2.mono ?_
    rintro n ⟨hmeq, hg⟩
    rw [MacroState.mDPA_prioSeq,
      MacroState.mPrio_eq_of_green nba _ (w n) dec (hmeq ▸ hg), hmeq]
  · -- no smaller priority occurs infinitely often
    intro p hp hp_freq
    have hevent : ∀ᶠ n in atTop,
        (mDPA nba σ dec σs).prioSeq w n ≠ p := by
      refine (hdom.and hgen).mono ?_
      rintro n ⟨hdomn, hgenn⟩ hpeq
      rw [MacroState.mDPA_prioSeq] at hpeq
      by_cases hkg : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
          ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
      · rw [MacroState.mPrio_eq_of_green nba _ (w n) dec hkg] at hpeq
        omega
      · rw [MacroState.mPrio_eq_of_not_green nba _ (w n) dec hkg] at hpeq
        by_cases hmk : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k
        · rw [hmk] at hkg
          exact absurd (hgenn hmk) hkg
        · omega
    obtain ⟨n, hn1, hn2⟩ := (hp_freq.and_eventually hevent).exists
    exact hn2 hn1

/-- **General red stabilization (`0 < r`)** for obligation #3: for a fixed tuple
    `i`, if no priority below `2r` occurs infinitely often (`r > 0`), then the
    rank `r` is red only finitely often in tuple `i`. -/
lemma red_fin_of_no_smaller (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {i : Fin σ.m} {r : ℕ} (_hrpos : 0 < r)
    (hno : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∀ᶠ n in atTop,
      r ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red := by
  classical
  have hno_small : ∀ s < r, ¬ ∃ᶠ n in atTop,
      s ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
    intro s hsr hf
    have hshort : ∃ᶠ n in atTop,
        mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec < 2 * r + 2 := by
      refine hf.mono ?_
      intro n hn
      have hle := mPrio_le_two_mul_add_two_of_mem_events nba
        (mRun nba σs dec (mInit nba σ) w n) (w n) dec hn
      omega
    have hge := Completeness.eventually_ge_of_no_iio
      (fun n => mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) (2 * r + 2) hno
    obtain ⟨n, h1, h2⟩ := (hshort.and_eventually hge).exists
    omega
  have hno_active : ∀ᶠ n in atTop,
      ∀ s, s ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec → r ≤ s := by
    have key : ∀ m, (∀ s < m, ¬ ∃ᶠ n in atTop,
          s ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) →
        ∀ᶠ n in atTop,
          ∀ s < m, s ∉ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Filter.Eventually.of_forall (fun n s hs => absurd hs (Nat.not_lt_zero s))
      | succ m ih =>
        intro hm
        have h1 := ih (fun s hs => hm s (Nat.lt_succ_of_lt hs))
        have h2 : ∀ᶠ n in atTop,
            m ∉ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec :=
          Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
        exact (h1.and h2).mono (fun n hn s hs =>
          match Nat.lt_succ_iff_lt_or_eq.mp hs with
          | Or.inl hlt => hn.1 s hlt
          | Or.inr heq => heq ▸ hn.2)
    exact (key r hno_small).mono (fun n hn s hs => le_of_not_gt (fun hlt => hn s hlt hs))
  by_contra h
  have hfreq : ∃ᶠ n in atTop,
      r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red :=
    (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
  have hodd : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 1 := by
    refine (hfreq.and_eventually hno_active).mono ?_
    intro n hn
    obtain ⟨hred, hna⟩ := hn
    have hmem : r ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      rw [mEvents, Set.mem_union]
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩)
    have hmkeq : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r := by
      unfold mK
      rw [dite_eq_left (show (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n)
          dec).Nonempty from ⟨r, hmem⟩)]
      exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨r, hmem⟩ (fun b hb => hna b hb))
    have hnotg : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∉ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      rw [hmkeq]
      intro hg
      rw [mGreen, Set.mem_iUnion] at hg
      obtain ⟨j, hj⟩ := hg
      by_cases hji : j = i
      · rw [hji] at hj
        exact mPruneOf_not_mem_green_of_mem_red nba
          (mRun nba σs dec (mInit nba σ) w n) (w n) dec i hred hj
      · exact mPruneOf_not_green_of_red_of_ne nba
          (mRun nba σs dec (mInit nba σ) w n) (w n) dec (Ne.symm hji) hred hj
    rw [mPrio_eq_of_not_green nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec hnotg, hmkeq]
  exact hno (2 * r + 1) (by omega) hodd

/-- **General obligation #3, green-witness case `0 < r`**: if the even min-i.o.
    rank `r` is green infinitely often and no smaller priority occurs i.o.,
    then `TailComplete` holds for a tuple `i` (chosen by finite pigeonhole) and
    `r`.  The `r = 0` case is handled separately (rank-0 non-increasingness). -/
theorem tailComplete_of_green_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') {r : ℕ} (hrpos : 0 < r)
    (hgreen_io : ∃ᶠ n in atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r ∧
      r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hno : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∃ i : Fin σ.m, ∃ j : ℕ, TailComplete nba σ dec σs w i j r := by
  classical
  have hfreq : ∃ᶠ n in atTop, ∃ i : Fin σ.m,
      r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green := by
    refine hgreen_io.mono ?_
    rintro n ⟨-, hg⟩
    rw [mGreen, Set.mem_iUnion] at hg
    exact hg
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hfreq
  have hr_lt : r < rankBound Q σ := by
    obtain ⟨n, hn⟩ := hgreen_io.exists
    have hle := mK_run_le nba σ σs dec w n
    rw [hn.1] at hle
    have hb : rankBound Q σ
        = 2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) + 1 := rfl
    omega
  have hred := red_fin_of_no_smaller nba σ σs dec w (i := i) hrpos hno
  have hprio : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 2 := by
    refine hgreen_io.mono ?_
    rintro n ⟨hmeq, hg⟩
    rw [mPrio_eq_of_green nba _ (w n) dec (hmeq ▸ hg), hmeq]
  have hQs := mRun_Qs_nonempty nba σ σs dec w hne htotal
  exact ⟨i, 0, hr_lt, fun n _ => hQs n, hred, hi, hprio, hno⟩

/-- **General obligation #3, green-witness case `r = 0`**: if rank `0` is green
    in tuple `i` infinitely often (with `mK = 0`) and rank `0` is red in tuple
    `i` only finitely often, then `TailComplete` holds for `i`, `r = 0`.  The
    red-finite hypothesis is the part not derivable from DPA acceptance alone
    (see the PLAN note); it is supplied by the settled-tuple argument. -/
theorem tailComplete_of_green_zero_of_settled (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (i : Fin σ.m)
    (hgreen_i : ∃ᶠ n in atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 0 ∧
      0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green)
    (hred : ∀ᶠ n in atTop,
      0 ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red)
    (hno0 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∃ j : ℕ, TailComplete nba σ dec σs w i j 0 := by
  classical
  have hr_lt : 0 < rankBound Q σ := by
    obtain ⟨n, hn⟩ := hgreen_i.exists
    have hle := mK_run_le nba σ σs dec w n
    rw [hn.1] at hle
    have hb : rankBound Q σ
        = 2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) + 1 := rfl
    omega
  have hQs := mRun_Qs_nonempty nba σ σs dec w hne htotal
  have hgreen' : ∃ᶠ n in atTop,
      0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green :=
    hgreen_i.mono (fun _ hn => hn.2)
  have hprio : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * 0 + 2 := by
    refine hgreen_i.mono ?_
    rintro n ⟨hmk, hg⟩
    have hmg : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      rw [hmk]; exact Set.mem_iUnion.mpr ⟨i, hg⟩
    rw [mPrio_eq_of_green nba _ (w n) dec hmg, hmk]
  exact ⟨0, hr_lt, fun n _ => hQs n, hred, hgreen', hprio, hno0⟩

/-- **Obligation #3 (completeness analysis), fully packaged:** if the modular
    DPA accepts `w`, then `TailComplete` holds for some tuple, rank and time —
    *given* the `r = 0` red-finiteness hypothesis `hzero_red` (for any tuple in
    which rank `0` is green i.o., rank `0` is red only finitely often; supplied
    by the settled-tuple argument).  For `r > 0` the red-finiteness is proven
    (`tailComplete_of_green_pos`), so only the `r = 0` fact is assumed. -/
theorem tailComplete_of_accepts_of_settled (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts (mDPA nba σ dec σs) w)
    (hzero_red : ∀ i : Fin σ.m,
      (∃ᶠ n in atTop,
        0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green) →
      ∀ᶠ n in atTop,
        0 ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red) :
    ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r := by
  classical
  obtain ⟨r, hgreen_io, hno⟩ := exists_green_frequently_of_accepts nba σ σs dec w hacc
  rcases Nat.eq_zero_or_pos r with hr | hrpos
  · subst hr
    have hgreen0 : ∃ᶠ n in atTop,
        0 ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec :=
      hgreen_io.mono (fun _ hn => hn.1 ▸ hn.2)
    obtain ⟨i, hgi⟩ := exists_tuple_green_frequently nba σ σs dec w hgreen0
    have hri := hzero_red i hgi
    have hgi' : ∃ᶠ n in atTop,
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 0 ∧
        0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green := by
      refine hgi.mono ?_
      intro n hg
      refine ⟨?_, hg⟩
      have hmem : 0 ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
        rw [mEvents, Set.mem_union]
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, hg⟩)
      unfold mK
      rw [dite_eq_left (show (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n)
        dec).Nonempty from ⟨0, hmem⟩)]
      exact le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)
    obtain ⟨j, hT⟩ :=
      tailComplete_of_green_zero_of_settled nba σ σs dec w hne htotal i hgi' hri
        (by simpa using hno)
    exact ⟨i, j, 0, hT⟩
  · have hgreen_io' : ∃ᶠ n in atTop,
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r ∧
        r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec :=
      hgreen_io.mono (fun _ hn => ⟨hn.1, hn.1 ▸ hn.2⟩)
    obtain ⟨i, j, hT⟩ :=
      tailComplete_of_green_pos nba σ σs dec w hne htotal hrpos hgreen_io' hno
    exact ⟨i, j, r, hT⟩

/-- **The capstone** (M5, thesis theorem p.273): the modular DPA accepts
    exactly the NBA's words, *given* the four Layer-3 obligations
    (`hSoundAnalysis`, `hSoundTransfer`, `hCompleteAnalysis`,
    `hCompleteTransfer`). -/
theorem modular_complete (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hSoundAnalysis : ωAcceptor.Accepts nba w → ∃ i : Fin σ.m, ∃ N : ℕ,
      TailSound nba σ dec σs w i N)
    (hSoundTransfer : ∀ (i : Fin σ.m) (N : ℕ), TailSound nba σ dec σs w i N →
      ωAcceptor.Accepts (mDPA nba σ dec σs) w)
    (hCompleteAnalysis : ωAcceptor.Accepts (mDPA nba σ dec σs) w →
      ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      TailComplete nba σ dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔ ωAcceptor.Accepts nba w := by
  constructor
  · intro hacc
    obtain ⟨i, j, r, hT⟩ := hCompleteAnalysis hacc
    exact hCompleteTransfer i j r hT
  · intro hacc
    obtain ⟨i, N, hS⟩ := hSoundAnalysis hacc
    exact hSoundTransfer i N hS

/-- **The m-general language theorem, modulo the event lemma.**  All of the
    framework is wired: given `SCCPreserving`, the `mK`/`mGreen` event conjunct,
    and the two completeness obligations, the modular DPA is language-equivalent
    to the NBA.  `hSoundAnalysis` is discharged by `tailSound_of_event`; the
    soundness transfer is `accepts_of_tailSound`. -/
theorem modular_language_of_event (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hSCC : SCCPreserving nba σ)
    (hEvent : ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
        k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec))
    (hCompleteAnalysis : ωAcceptor.Accepts (mDPA nba σ dec σs) w →
      ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      TailComplete nba σ dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔ ωAcceptor.Accepts nba w :=
  modular_complete nba σ dec σs w
    (fun hacc => tailSound_of_event nba σ σs dec w hSCC hacc hEvent)
    (fun _ _ hT => accepts_of_tailSound nba σ σs dec w hT)
    hCompleteAnalysis hCompleteTransfer

/-- **The m-general language theorem, modulo the red-killing.**  Given
    `SCCPreserving`, that `mK` is eventually not red, that the event set is
    nonempty at `k`-hits, and the completeness obligations, the modular DPA is
    language-equivalent to the NBA.  `hSoundAnalysis` is
    `tailSound_of_event` fed by `hEvent_of_eventually_not_mRed`. -/
theorem modular_language_of_not_mRed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hSCC : SCCPreserving nba σ) (k : ℕ)
    (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k)
    (hnred : ∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hev : ∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty)
    (hCompleteAnalysis : ωAcceptor.Accepts (mDPA nba σ dec σs) w →
      ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      TailComplete nba σ dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔ ωAcceptor.Accepts nba w :=
  modular_language_of_event nba σ σs dec w hSCC
    (hEvent_of_eventually_not_mRed nba σ σs dec w k hklt hdom hhits hnred hev)
    hCompleteAnalysis hCompleteTransfer

section

variable [Fintype Q]

/-- **Global-dense `profileAtGlobal` stabilizes:** given per-step `profileLEk k`
    monotonicity of the global profile from `M` on, its `k`-cut is eventually
    constant (generic `profile_stabilizes` + `profileAtGlobal_hbounded`).  This
    is the global Step 2; it consumes the global Step 1 conclusion. -/
lemma profileAtGlobal_stabilizes (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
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

end

/-- **Existence of the rank-`r` successor position**: a rank-`r` entry of the
pruned slice yields a `finalComp` position of rank `r`, provided `r ≤ mK`
(the merge threshold) and `r` is frozen (`rankShift … r = r`). -/
lemma finalComp_exists_rank_of_slice [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length) {r : ℕ}
    (hk_le : r ≤ mK nba s x dec)
    (hfrozen : rankShift (allRanks nba s x dec σs) r = r)
    (sl : Fin (mPruneOf nba s x dec i).slice.length)
    (hsl : ((mPruneOf nba s x dec i).slice.get sl).r = r) :
    ∃ p : Fin (finalComp nba s x dec σs i).arity,
      ((finalComp nba s x dec σs i).rank p).val = r := by
  classical
  let sp := σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
    (mGreen nba s x dec) hm
  have hsl' : ((mPruneOf nba s x dec i).slice[sl.val]'sl.isLt).r = r := by
    have h := hsl; rw [List.get_eq_getElem] at h; exact h
  have hmerged : (mergedEntry (mPruneOf nba s x dec i).slice sp
      ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩).r = r :=
    mergedEntry_rank_eq_of_member sp hk_le sl hsl'
  have hgK_lt : (sp.grp sl : ℕ) < (finalComp nba s x dec σs i).arity := by
    rw [show (finalComp nba s x dec σs i).arity
        = (mergedSlices nba s x dec σs i).length from rfl,
      mergedSlices_pos nba s x dec σs i hm, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax sl)
  refine ⟨⟨sp.grp sl, hgK_lt⟩, ?_⟩
  have hraw : ((mergedSlices nba s x dec σs i).get ⟨sp.grp sl, hgK_lt⟩).r = r := by
    have hms := mergedSlices_pos nba s x dec σs i hm
    have hget : (mergedSlices nba s x dec σs i).get ⟨sp.grp sl, hgK_lt⟩
        = mergedEntry (mPruneOf nba s x dec i).slice sp
            ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩ := by
      rw [List.get_of_eq hms, List.get_eq_getElem]
      exact mergeSlice_getElem sp (j := ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩)
        (by rw [mergeSlice_length]; exact Nat.lt_succ_of_le (sp.grp_le_grpMax sl))
    rw [hget]; exact hmerged
  change rankShift (allRanks nba s x dec σs)
    ((mergedSlices nba s x dec σs i).get ⟨sp.grp sl, hgK_lt⟩).r = r
  rw [hraw, hfrozen]

/-- **Every current component rank reappears in the next step's relocated
pre-slice.**  Each component slot spawns a right child inheriting its rank
(`mStep_rightChild_rank`), so the rank is present before `prune`.  This is the
"smaller ranks are all still there" pool used to show the important rank is
`≤ poolSize` and renormalization fixes it (thesis: the minimum event rank is
stable). -/
lemma mem_reloc_preSlice_of_comp_rank (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (j : Fin (s.comps i).arity) :
    ((s.comps i).rank j).val
      ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) := by
  classical
  obtain ⟨hstep, hrank⟩ := mStep_rightChild_rank nba σ s x i j
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)
  rw [mReloc_toPreSlice, List.map_append]
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨F (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩),
    List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, ?_⟩
  change (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩).r = ((s.comps i).rank j).val
  rw [List.get_eq_getElem, hrank]

/-- **Existence persists across a step:** if rank `r` is a component rank at
state `s` and `r` is not red at the step (`r ∉ red_i`), then rank `r` is again a
component rank of `finalComp` (the successor component), using `r ≤ mK` and
frozenness.  (The right child inherits the rank `r`; `r ∉ red` keeps it in the
pruned slice.) -/
lemma exists_comp_rank_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (mPruneOf nba s x dec i).red)
    (hk_le : r ≤ mK nba s x dec)
    (hfrozen : rankShift (allRanks nba s x dec σs) r = r) :
    ∃ p : Fin (finalComp nba s x dec σs i).arity,
      ((finalComp nba s x dec σs i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  obtain ⟨hstep, hrank⟩ := mStep_rightChild_rank nba σ s x i j
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)
  have hreloc : r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) := by
    rw [mReloc_toPreSlice, List.map_append]
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨F (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩),
      List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, ?_⟩
    change (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩).r = r
    rw [List.get_eq_getElem, hrank, hj]
  have hsl_mem := not_red_mem_slice_of_rank nba σ s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl_mem
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (mPruneOf nba s x dec i).slice.length := ⟨sl, hsl_idx⟩
  have hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((mPruneOf nba s x dec i).slice.get slF).r = r := by
    change ((mPruneOf nba s x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact finalComp_exists_rank_of_slice nba σ σs dec s x i hm hk_le hfrozen slF hsl_r

/-- **Offset covering:** every `q < totalArity` is `offset i + j` for a position
`j` in tuple `i`. -/
lemma offset_cover {s : MacroState Q σ} {q : ℕ} (hq : q < s.totalArity) :
    ∃ (i : Fin σ.m) (j : Fin (s.comps i).arity), s.offset i + (j : ℕ) = q := by
  have aux : ∀ (n : ℕ) (hn : n ≤ σ.m), ∀ q, q < s.offsetNat n hn →
      ∃ (i : Fin σ.m) (_ : (i : ℕ) < n) (j : Fin (s.comps i).arity),
        s.offset i + (j : ℕ) = q := by
    intro n
    induction n with
    | zero =>
      intro hn q hq
      simp only [MacroState.offsetNat_zero] at hq
      exact absurd hq (Nat.not_lt_zero q)
    | succ n ih =>
      intro hn q hq
      rw [MacroState.offsetNat_succ] at hq
      set O := s.offsetNat n (Nat.le_of_succ_le hn) with hO
      set A := (s.comps ⟨n, Nat.lt_of_succ_le hn⟩).arity with hA
      by_cases hqn : q < O
      · obtain ⟨i, hin, j, h⟩ := ih (Nat.le_of_succ_le hn) q (hO ▸ hqn)
        exact ⟨i, Nat.lt_succ_of_lt hin, j, h⟩
      · have hqn' : O ≤ q := not_lt.mp hqn
        have harm : q - O < A := by omega
        refine ⟨⟨n, Nat.lt_of_succ_le hn⟩, Nat.lt_succ_self n, ⟨q - O, harm⟩, ?_⟩
        have hoff : s.offset ⟨n, Nat.lt_of_succ_le hn⟩ = O := by
          rw [MacroState.offset, hO]
        rw [hoff]
        change O + (q - O) = q
        omega
  obtain ⟨i, -, j, h⟩ := aux σ.m le_rfl q (by simpa [MacroState.totalArity] using hq)
  exact ⟨i, j, h⟩

/-- **Every rank below `stepPool + σ.m` occurs in the relocated pre-slice.** Old
component ranks (`< poolSize`), fresh left-child ranks (`< stepPool`), and the
`S_new` ranks (`< stepPool + σ.m`) together cover `0 … stepPool+σ.m-1`. -/
lemma mReloc_preSlice_rank_mem [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {n : ℕ} (hn : 0 < n) {v : ℕ}
    (hv : v < (mState nba σ σs w n).stepPool + σ.m) :
    ∃ i : Fin σ.m, v ∈ ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice.map
      (·.r) := by
  classical
  let s := mState nba σ σs w n
  let x := w n
  rcases Nat.lt_or_ge v s.poolSize with hvold | hvnew
  · obtain ⟨i, j, hj⟩ := comps_rank_dense nba σ σs w hn (n := n) hvold
    refine ⟨i, ?_⟩
    have h := mem_reloc_preSlice_of_comp_rank (nba := nba) (σ := σ) s x i j
    rw [hj] at h
    simpa only [s, x] using h
  · have hvq : s.poolSize + (v - s.poolSize) = v := by
      rw [Nat.add_comm]; exact Nat.sub_add_cancel hvnew
    rcases Nat.lt_or_ge v s.stepPool with hvfresh | hvsnew
    · obtain ⟨i, j, hoff⟩ := offset_cover (s := s) (q := v - s.poolSize) (by
        rw [Nat.sub_lt_iff_lt_add hvnew]
        have hsp : s.stepPool = s.poolSize + s.totalArity := rfl
        exact Nat.add_comm s.poolSize s.totalArity ▸ (hsp ▸ hvfresh))
      obtain ⟨hpos, hrank⟩ := mStep_leftChild_rank nba σ s x i j
      refine ⟨i, ?_⟩
      rw [mReloc_toPreSlice, List.map_append, List.mem_append]
      left
      have hsr : (((mStep nba s x).comps i).toPreSlice.get
          ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val, hpos⟩).r
          = v := by
        rw [List.get_eq_getElem, hrank]
        calc s.poolSize + s.offset i + (j : ℕ)
            = s.poolSize + (s.offset i + (j : ℕ)) := by omega
          _ = s.poolSize + (v - s.poolSize) := by rw [hoff]
          _ = v := hvq
      refine List.mem_map.mpr ⟨_, List.mem_map.mpr
        ⟨_, List.get_mem _
            ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val, hpos⟩,
          rfl⟩, ?_⟩
      simpa using hsr
    · have hi : v - s.stepPool < σ.m := by
        rw [Nat.sub_lt_iff_lt_add hvsnew]
        exact Nat.add_comm s.stepPool σ.m ▸ hv
      refine ⟨⟨v - s.stepPool, hi⟩, ?_⟩
      rw [mReloc_toPreSlice, List.map_append, List.mem_append]
      right
      refine List.mem_map.mpr ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      change s.stepPool + (v - s.stepPool) = v
      rw [Nat.add_comm]; exact Nat.sub_add_cancel hvsnew

/-- **Density of `allRanks` below `r` from "no event below `r`"** (the
stabilization argument): if `r ≤ mK` and no rank `< r` is an event, then every
`v < r` is a present global rank.  Unlike `allRanks_dense_below_k` this needs no
`r ≤ poolSize` hypothesis (fresh and `S_new` ranks are covered by
`mReloc_preSlice_rank_mem`). -/
lemma allRanks_dense_below_of_no_events [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {n r : ℕ}
    (hn : 0 < n) (hrB : r < (mState nba σ σs w n).stepPool + σ.m)
    (hk_le : r ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hno : ∀ v < r, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)) :
    ∀ v < r, v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs := by
  intro v hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let s : MacroState Q σ := mState nba σ σs w (m + 1)
  let x : Symbol := w (m + 1)
  have hvr : v < s.stepPool + σ.m := lt_trans hv (by simpa only [s] using hrB)
  obtain ⟨i, hmem⟩ := mReloc_preSlice_rank_mem nba σ σs w (n := m + 1) (by omega) (v := v)
    (by simpa only [s, x] using hvr)
  have hvred : v ∉ (mPruneOf nba s x (ambientDec Q) i).red := by
    intro hred
    exact (hno v hv) (Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩))
  have hsl : v ∈ (mPruneOf nba s x (ambientDec Q) i).slice.map (·.r) :=
    not_red_mem_slice_of_rank nba σ s x (ambientDec Q) i hmem hvred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl
  obtain ⟨sl, hsl_slice, hsl_e⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (mPruneOf nba s x (ambientDec Q) i).slice.length := ⟨sl, hsl_slice⟩
  have hsl_r : ((mPruneOf nba s x (ambientDec Q) i).slice[sl]'hsl_slice).r = v := by
    rw [hsl_e]; exact her
  have hpos : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨_, he⟩
  let σg := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hpos
  have hvk : v < mK nba s x (ambientDec Q) := lt_of_lt_of_le hv (by simpa only [s, x] using hk_le)
  have hmerged : (mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice σg
      ⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩).r = v :=
    mergedEntry_rank_of_lt_k (sl := slF) σg hsl_r hvk
  have hms := mergedSlices_pos nba s x (ambientDec Q) σs i hpos
  have hmm : v ∈ (mergedSlices nba s x (ambientDec Q) σs i).map (·.r) := by
    rw [hms]
    refine List.mem_map.mpr ⟨_, ?_, hmerged⟩
    rw [mergeSlice_eq]
    exact List.mem_ofFn.mpr ⟨⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩, rfl⟩
  rw [allRanks, List.mem_flatten]
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hmm⟩

/-- **The important rank is stabilized:** if `r ≤ mK` and no rank `< r` is an
event, then the global renumbering fixes `r` (`rankShift (allRanks) r = r`). -/
lemma rankShift_allRanks_eq_of_no_events [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {n r : ℕ}
    (hn : 0 < n) (hrB : r < (mState nba σ σs w n).stepPool + σ.m)
    (hk_le : r ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hno : ∀ v < r, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)) :
    rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) r = r :=
  rankShift_allRanks_eq_of_density nba _ (w n) (ambientDec Q) σs
    (allRanks_dense_below_of_no_events nba σ σs w hn hrB hk_le hno)


section

variable [Fintype Q]

/-- The modular ψ group contains the whole weakened right child. -/
lemma mhpsi_subset (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i) ⊆
      (finalComp nba s x dec σs i).sets (mhpsi nba s x dec σs i p hne) :=
  (rightChild_weakened_group nba s x dec σs i p hne).choose_spec.1

/-! ## Global-dense `hmono_step` (faithful scale: `toRankTuple`, thesis global ranks) -/

/-- **Global-dense `hmono`:** iterating `hmono_step_global`, the run's global
    rank-profile at any later time is `profileLEk k`-dominated by its profile at
    time `N`. -/
theorem hmono_global (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (k N : ℕ)
    (hstep_mono : ∀ n p, u (n + 1) ∈ MComponent.reducedSucc nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) →
        profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
          (RankTuple.rankProfile
            ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple p)) :
    ∀ m, profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (N + m))
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt N) := by
  intro m
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    exact profileLEk_trans k
      (hmono_step_global nba σ σs dec w u i hstart hrun hprt k (N + m)
        (hstep_mono (N + m))) ih

/-- **Successor `profileAtGlobal` in terms of `finalComp`:** at time `n+1` the
    run component is exactly `finalComp` of the time-`n` macro-state. -/
lemma profileAtGlobal_succ_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ (h : u (n + 1) ∈ (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).Qt),
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)
        = RankTuple.rankProfileOf
            (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple
            (u (n + 1)) h := by
  refine ⟨?_, ?_⟩
  · have h := (mRun_tracks nba σ σs dec hstart hrun).2 (n + 1) i (hprt (n + 1))
    simpa only [mRun_succ, mTransition] using h
  · unfold profileAtGlobal
    simp only [mRun_succ, mTransition]

/-- **`mhpsiF` group contains the whole weakened right child** (finalComp-typed
    `mhpsi_subset`): analogous to `mhpsi_subset`, via `mhpsiR_mergedEntry`. -/
lemma mhpsiF_subset (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i)
      ⊆ (finalComp nba s x dec σs i).sets (mhpsiF nba s x dec σs i p hne) := by
  intro q hq
  set hsp := rightChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mhpsiR nba s x dec σs i p hne with hg0
  have hq_slice : q ∈ ((mPruneOf nba s x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (mhpsiR_val nba s x dec σs i p hne).symm
  have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := finalComp_sets_mergedEntry nba σ σs dec s x i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [mhpsiF_val, hg0]

/-- **Successor profile: right-child case.**  If `u (n+1)` lies in the weakened
    right child of `p` (hence is tracked by tuple `i`, so not relocated), then
    the successor's global profile is exactly the `finalComp` rank profile at
    `mhpsiF p`. -/
lemma profileAtGlobal_succ_eq_rightChild (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hne : (MComponent.rightChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).Nonempty)
    (hu : u (n + 1) ∈ MComponent.rightChild nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n))
    (huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i) :
    profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)
      = RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple
          (mhpsiF nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i p hne) := by
  obtain ⟨h, heq⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt n
  rw [heq]
  have hmem : u (n + 1) ∈
      (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).sets
        (mhpsiF nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i p hne) :=
    mhpsiF_subset nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i p hne ⟨hu, huW⟩
  exact RankTuple.rankProfileOf_eq_of_mem
    (c := (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple)
    (u (n + 1)) h
    (mhpsiF nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i p hne) hmem

/-- **One-step profile non-worsening via the total `mhpsiFOr`** (no global
    nonemptiness hypothesis): the `finalComp` successsor's rank profile at the
    `mhpsiFOr`-image of a `< k` position is `profileLEk`-dominated by the original
    position's rank profile.  `hne` is derived from rank via
    `rc_weakened_nonempty_of_rank_lt`. -/
lemma step_profile_mono_mhpsiFOr (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiFOr nba s x dec σs i dflt p))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  RankTuple.cross_component_profileLEk_chain (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple
    (fun q => mhpsiFOr nba s x dec σs i dflt q)
    (fun q => ((s.comps i).rank q : ℕ) < k)
    (fun q hq => by
      have hne_q := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hq
      rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hne_q]
      exact mhpsiF_rank_le nba s x dec σs i hk kdom q hne_q hq)
    (fun q hq => mhpsiFOr_parent nba s x dec σs i hk kdom dflt hq)
    (fun q hq q' hq' => by
      have hlt := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
      rw [Fin.lt_def] at hlt; omega)
    k p hp

omit [Fintype Q] in
/-- **Relocated component left-child set at `2j`:** `leftChild(j) \ Wᵢ`. -/
lemma relocated_sets_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    ((mReloc nba s x).comps i).sets ⟨2 * (j : ℕ), hpos⟩
      = MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hsplit : (s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨0, by omega⟩) :=
    MComponent.stepSplit_eq_of_val (s.comps i) ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      (j : ℕ) j.isLt ⟨0, by omega⟩ (by simp)
  have hvalL : ((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    rw [hsplit]
  have hsetL : (s.comps i).stepSet nba x ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = MComponent.leftChild nba (s.comps i) j x := by
    rw [MComponent.stepSet_left (nba := nba) (c := s.comps i) (x := x)
      (j := ⟨2 * (j : ℕ), by have := j.isLt; omega⟩) hvalL, hsplit]
  have hstep : (mStep nba s x).comps i
      = MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb := rfl
  have harity : ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 := by rw [hstep]; rfl
  have hpos' : 2 * (j : ℕ) < ((mStep nba s x).comps i).arity := by rw [harity]; omega
  have hcast : (⟨2 * (j : ℕ), hpos⟩ : Fin (((mStep nba s x).comps i).arity + 1))
      = Fin.castSucc ⟨2 * (j : ℕ), hpos'⟩ := Fin.ext rfl
  change ((mReloc nba s x).comps i).sets ⟨2 * (j : ℕ), hpos⟩ = _
  rw [show ((mReloc nba s x).comps i).sets ⟨2 * (j : ℕ), hpos⟩
      = StepState.relocatedSets (mStep nba s x) i ⟨2 * (j : ℕ), hpos⟩ from rfl]
  rw [hcast, StepState.relocatedSets_castSucc, Relocate.Scircle]
  rw [show ((mStep nba s x).comps i).sets ⟨2 * (j : ℕ), hpos'⟩
      = MComponent.leftChild nba (s.comps i) j x from hsetL]

omit [Fintype Q] in
/-- **Relocated pre-slice left-child set at `2j`:** `leftChild(j) \ Wᵢ`. -/
lemma relocated_preSlice_sets_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hj : 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    (((mReloc nba s x).comps i).toPreSlice[2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hj)).s
      = MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  rw [toPreSlice_getElem]
  exact relocated_sets_leftChild nba s x i j hj

/-- **Left-child group is left of the `mhpsiF` group.** -/
lemma leftChild_group_le_mhpsiF (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (q : Q) (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    ∃ (g : Fin (finalComp nba s x dec σs i).arity),
      q ∈ (finalComp nba s x dec σs i).sets g ∧
      (g : ℕ) ≤ (mhpsiF nba s x dec σs i p
        (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hp) : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hlen : ps.length = (s.comps i).arity * 2 + 1 := by
    rw [hps, MComponent.toPreSlice_length]; rfl
  have hlen' : ps.length = ((mReloc nba s x).comps i).arity := by
    rw [hps, MComponent.toPreSlice_length]
  have hp2 : 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hp21 : 1 + 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hsetL : ((ps[2 * (p : ℕ)]'hp2)).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p (by rw [← hlen']; exact hp2)
  have hsetR : ((ps[1 + 2 * (p : ℕ)]'hp21)).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p (by rw [← hlen']; exact hp21)
  have hne_lc : (ps[2 * (p : ℕ)]'hp2).s.Nonempty := by
    rw [hsetL]; exact ⟨q, hq, hqW⟩
  have hne_rc := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hp
  have hne_rc' : (ps[1 + 2 * (p : ℕ)]'hp21).s.Nonempty := by rw [hsetR]; exact hne_rc
  obtain ⟨aL, aR, haL, haR, hsL, hsR, haLR⟩ :=
    prune_slice_s_order ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ)) hp2 hp21 (by omega)
      hne_lc hne_rc'
  have hsL' : ((mPruneOf nba s x dec i).slice[aL]'haL).s = (ps[2 * (p:ℕ)]'hp2).s := hsL
  have hsR' : ((mPruneOf nba s x dec i).slice[aR]'haR).s = (ps[1 + 2 * (p:ℕ)]'hp21).s := hsR
  have hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hsp := rightChild_survivor_pos nba s x dec i p hne_rc
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hsetRsp : ((mPruneOf nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
      = (ps[1 + 2 * (p:ℕ)]'hp21).s :=
    hsp.choose_spec.choose_spec.1.trans hsetR.symm
  have haR_eq : aR = hsp.choose :=
    prune_slice_set_injective ps hdisj aR hsp.choose haR hsp.choose_spec.choose
      (hsR'.trans hsetRsp.symm)
  set g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨(σm.grp ⟨aL, haL⟩), by
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ with hg
  refine ⟨g, ?_, ?_⟩
  · have hq_slice : q ∈ ((mPruneOf nba s x dec i).slice[aL]'haL).s := by
      rw [hsL']; rw [hsetL]; exact ⟨hq, hqW⟩
    have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice σm
        ⟨(g : ℕ), hgtop g⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aL, haL⟩, by rw [hg], hq_slice⟩
    have hfin := finalComp_sets_mergedEntry nba σ σs dec s x i hm ⟨(g : ℕ), hgtop g⟩ hq_me
    simpa only [hg] using hfin
  · have hmval : (mhpsiF nba s x dec σs i p hne_rc : ℕ) = (σm.grp ⟨aR, haR⟩ : ℕ) := by
      have h1 : (mhpsiF nba s x dec σs i p hne_rc : ℕ)
          = (σm.grp ⟨hsp.choose, hsp.choose_spec.choose⟩ : ℕ) := by
        rw [mhpsiF_val]
        exact mhpsiR_val nba s x dec σs i p hne_rc
      rw [h1]
      exact congrArg (fun f : Fin (mPruneOf nba s x dec i).slice.length =>
        (σm.grp f : ℕ)) (Fin.ext haR_eq).symm
    have hm2 : (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (σm.grp ⟨aR, haR⟩ : ℕ) :=
      σm.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (le_of_lt haLR)
    change (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (mhpsiF nba s x dec σs i p hne_rc : ℕ)
    omega

/-- **Left-child profile bridge (abstract state).**  For a tracked accepting
    successor `q` of position `p`'s weakened left child, `profileLEk k` holds of
    (`rankProfileOf q`) vs (`rankProfile (mhpsiFOr p)`) at the global scale. -/
lemma leftChild_profile_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (q : Q) (hqt : q ∈ (finalComp nba s x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    profileLEk k
      (RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiFOr nba s x dec σs i dflt p)) := by
  obtain ⟨elem, helem⟩ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hp
  obtain ⟨g, hmem_g, hgle⟩ :=
    leftChild_group_le_mhpsiF nba s x dec σs i kdom p hp q hq hqW
  have hsub := mhpsiF_subset nba s x dec σs i p ⟨elem, helem⟩
  have helem_set : elem ∈ (finalComp nba s x dec σs i).sets
      (mhpsiF nba s x dec σs i p ⟨elem, helem⟩) := hsub helem
  have helem_qt : elem ∈ (finalComp nba s x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone
    (finalComp nba s x dec σs i).toRankTuple k helem_qt hqt
    (mhpsiF nba s x dec σs i p ⟨elem, helem⟩) helem_set g hmem_g hgle
  have helem_prof : RankTuple.rankProfileOf
      (finalComp nba s x dec σs i).toRankTuple elem helem_qt
      = RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiF nba s x dec σs i p ⟨elem, helem⟩) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := (finalComp nba s x dec σs i).toRankTuple) elem helem_qt
      (mhpsiF nba s x dec σs i p ⟨elem, helem⟩) helem_set
  have hor : mhpsiFOr nba s x dec σs i dflt p
      = mhpsiF nba s x dec σs i p ⟨elem, helem⟩ :=
    mhpsiFOr_of_nonempty nba s x dec σs i dflt p ⟨elem, helem⟩
  rw [hor, ← helem_prof]
  exact hmono

/-- **Successor profile after an accepting (left-child) run step.** -/
lemma profileAtGlobal_succ_le_leftChild (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (dflt : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hp : (((mRun nba σs dec (mInit nba σ) w n).comps i).rank p : ℕ) < k)
    (hu : u (n + 1) ∈ MComponent.leftChild nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n))
    (huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i) :
    profileLEk k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      (RankTuple.rankProfile
        (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple
        (mhpsiFOr nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i dflt p)) := by
  obtain ⟨h, heq⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt n
  rw [heq]
  exact leftChild_profile_le nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i
    kdom dflt p hp (u (n + 1)) h hu huW

/-- **One-step successor profile monotonicity, `< k` case** (both accepting and
    non-accepting successors), via the left- and right-child bridges. -/
lemma step_profile_mono_succ_of_rank_lt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (dflt : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hp : (((mRun nba σs dec (mInit nba σ) w n).comps i).rank p : ℕ) < k)
    (hu : u (n + 1) ∈ MComponent.reducedSucc nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)) :
    profileLEk k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      (RankTuple.rankProfile (((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple) p) := by
  have huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (n + 1))
  have hne : (MComponent.rightChild nba ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).Nonempty :=
    rc_weakened_nonempty_of_rank_lt nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i kdom p hp
  have hstep := step_profile_mono_mhpsiFOr nba (mRun nba σs dec (mInit nba σ) w n)
    (w n) dec σs i hk kdom dflt p hp
  by_cases hacc : u (n + 1) ∈ nba.accept
  · have hl : u (n + 1) ∈ MComponent.leftChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) := ⟨hu, hacc⟩
    exact profileLEk_trans k
      (profileAtGlobal_succ_le_leftChild nba σ σs dec w u i hstart hrun hprt n k kdom
        dflt p hp hl huW)
      hstep
  · have hr : u (n + 1) ∈ MComponent.rightChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) := ⟨hu, hacc⟩
    rw [profileAtGlobal_succ_eq_rightChild nba σ σs dec w u i hstart hrun hprt n p hne hr huW]
    rw [mhpsiFOr_of_nonempty nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i dflt p hne]
      at hstep
    exact hstep

/-- **Rank identity stability below `k`:** if `allRanks` is dense below `k` (the
    consequence of "no event below `k`", `allRanks_dense_below_of_no_events`) and
    a `finalComp` entry's merged rank is `< k`, then its global rank equals the
    merged rank — the surviving set keeps its rank identity across the step. -/
lemma finalComp_rank_eq_merged_of_lt_k (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hg : ((mergedSlices nba s x dec σs i).get g).r < k) :
    ((finalComp nba s x dec σs i).rank g).val
      = ((mergedSlices nba s x dec σs i).get g).r := by
  rw [finalComp_rank_val]
  exact rankShift_allRanks_eq_of_density nba s x dec σs
    (fun v hv => hdense v (lt_trans hv hg))

/-- **ψ preserves rank identity below `k`:** for a `< k` position `p`, the
    `finalComp` global rank of `mhpsiF p` is *exactly* `(s.comps i).rank p`
    (given global density below `k`).  This is the "surviving set keeps its rank
    across the step" identity used to link global rank pools. -/
lemma mhpsiF_finalComp_rank_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i p hne)).val
      = ((s.comps i).rank p : ℕ) := by
  have hme := mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom p hne hjk
  rw [finalComp_rank_eq_merged_of_lt_k nba s x dec σs i hdense
    (mhpsiF nba s x dec σs i p hne) (by rw [hme]; exact hjk)]
  exact hme

/-- **`finalComp` rank reflection `≥ k` (global):** if `allRanks` is dense below
    `k` and an entry's merged rank is `≥ k`, then its `finalComp` global rank is
    also `≥ k`.  Global replacement for the base's per-tuple
    `merged_normalize_rank_ge_k_of_group_ge`, using `rankShift` monotonicity and
    the stable `k` boundary. -/
lemma finalComp_rank_ge_k_of_merged_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hg : k ≤ ((mergedSlices nba s x dec σs i).get g).r) :
    k ≤ ((finalComp nba s x dec σs i).rank g).val := by
  rw [finalComp_rank_val]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hg

lemma leftChild_group_le_mhpsiF_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (q : Q) (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    ∃ (g : Fin (finalComp nba s x dec σs i).arity),
      q ∈ (finalComp nba s x dec σs i).sets g ∧
      (g : ℕ) ≤ (mhpsiF nba s x dec σs i p
        hneP : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hlen : ps.length = (s.comps i).arity * 2 + 1 := by
    rw [hps, MComponent.toPreSlice_length]; rfl
  have hlen' : ps.length = ((mReloc nba s x).comps i).arity := by
    rw [hps, MComponent.toPreSlice_length]
  have hp2 : 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hp21 : 1 + 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hsetL : ((ps[2 * (p : ℕ)]'hp2)).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p (by rw [← hlen']; exact hp2)
  have hsetR : ((ps[1 + 2 * (p : ℕ)]'hp21)).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p (by rw [← hlen']; exact hp21)
  have hne_lc : (ps[2 * (p : ℕ)]'hp2).s.Nonempty := by
    rw [hsetL]; exact ⟨q, hq, hqW⟩
  have hne_rc := hneP
  have hne_rc' : (ps[1 + 2 * (p : ℕ)]'hp21).s.Nonempty := by rw [hsetR]; exact hne_rc
  obtain ⟨aL, aR, haL, haR, hsL, hsR, haLR⟩ :=
    prune_slice_s_order ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ)) hp2 hp21 (by omega)
      hne_lc hne_rc'
  have hsL' : ((mPruneOf nba s x dec i).slice[aL]'haL).s = (ps[2 * (p:ℕ)]'hp2).s := hsL
  have hsR' : ((mPruneOf nba s x dec i).slice[aR]'haR).s = (ps[1 + 2 * (p:ℕ)]'hp21).s := hsR
  have hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hsp := rightChild_survivor_pos nba s x dec i p hne_rc
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hsetRsp : ((mPruneOf nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
      = (ps[1 + 2 * (p:ℕ)]'hp21).s :=
    hsp.choose_spec.choose_spec.1.trans hsetR.symm
  have haR_eq : aR = hsp.choose :=
    prune_slice_set_injective ps hdisj aR hsp.choose haR hsp.choose_spec.choose
      (hsR'.trans hsetRsp.symm)
  set g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨(σm.grp ⟨aL, haL⟩), by
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ with hg
  refine ⟨g, ?_, ?_⟩
  · have hq_slice : q ∈ ((mPruneOf nba s x dec i).slice[aL]'haL).s := by
      rw [hsL']; rw [hsetL]; exact ⟨hq, hqW⟩
    have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice σm
        ⟨(g : ℕ), hgtop g⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aL, haL⟩, by rw [hg], hq_slice⟩
    have hfin := finalComp_sets_mergedEntry nba σ σs dec s x i hm ⟨(g : ℕ), hgtop g⟩ hq_me
    simpa only [hg] using hfin
  · have hmval : (mhpsiF nba s x dec σs i p hne_rc : ℕ) = (σm.grp ⟨aR, haR⟩ : ℕ) := by
      have h1 : (mhpsiF nba s x dec σs i p hne_rc : ℕ)
          = (σm.grp ⟨hsp.choose, hsp.choose_spec.choose⟩ : ℕ) := by
        rw [mhpsiF_val]
        exact mhpsiR_val nba s x dec σs i p hne_rc
      rw [h1]
      exact congrArg (fun f : Fin (mPruneOf nba s x dec i).slice.length =>
        (σm.grp f : ℕ)) (Fin.ext haR_eq).symm
    have hm2 : (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (σm.grp ⟨aR, haR⟩ : ℕ) :=
      σm.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (le_of_lt haLR)
    change (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (mhpsiF nba s x dec σs i p hne_rc : ℕ)
    omega

/-- **Left-child `≥k` seam:** for an accepting successor `q ∈ leftChild p` (with
    weakened right child nonempty) and `c.rank p ≥ k`,
    `profileLEk k (rankProfileOf finalComp q) (rankProfile c p)` — via
    `leftChild_group_le_mhpsiF_of_nonempty` + `profile_monotone`, then the
    right-child `≥k` seam `mhpsiF_profileLEk_ge`. -/
theorem mhpsiF_profileLEk_ge_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (finalComp nba s x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    profileLEk k
      (RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  obtain ⟨g, hqmem, hgle⟩ :=
    leftChild_group_le_mhpsiF_of_nonempty nba s x dec σs i p hneP q hq hqW
  have hsub := mhpsiF_subset nba s x dec σs i p hneP
  have hneP' := hneP
  obtain ⟨elem, helem⟩ := hneP'
  have helem_set : elem ∈ (finalComp nba s x dec σs i).sets
      (mhpsiF nba s x dec σs i p hneP) := hsub helem
  have helem_qt : elem ∈ (finalComp nba s x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone (finalComp nba s x dec σs i).toRankTuple k
    helem_qt hqt (mhpsiF nba s x dec σs i p hneP) helem_set g hqmem hgle
  have helem_prof : RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple
        elem helem_qt
      = RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiF nba s x dec σs i p hneP) :=
    RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba s x dec σs i).toRankTuple)
      elem helem_qt (mhpsiF nba s x dec σs i p hneP) helem_set
  rw [helem_prof] at hmono
  exact profileLEk_trans k hmono
    (mhpsiF_profileLEk_ge nba s x dec σs i hk kdom hdense dlt p hneP hge)



/-! ### Generalized child-slot ψ machinery (left child)

The `mhpsiR`/`mhpsiF` right-child ψ-group machinery is built from a *survivor
witness* in the right-child slot `1 + 2p`.  The left-child `≥k` seam needs the
analogous group over the **left** slot `2p` (which may be nonempty even when the
right child is empty).  We port the witness/rank/subset facts to the left slot. -/

/-- The merge-spec group value of `mlpsiR`. -/
lemma mlpsiR_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiR nba s x dec σs i p hne : ℕ)
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp
        ⟨(leftChild_survivor_pos nba s x dec i p hne).choose,
          (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩ := rfl

/-- The value of `mlpsiF` is the merge-spec group value of `mlpsiR`. -/
@[simp] lemma mlpsiF_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiF nba s x dec σs i p hne).val = (mlpsiR nba s x dec σs i p hne).val := rfl

/-- **The weakened left child lies in the `mlpsiF` group.** -/
lemma mlpsiF_subset (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i)
      ⊆ (finalComp nba s x dec σs i).sets (mlpsiF nba s x dec σs i p hne) := by
  intro q hq
  set hsp := leftChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mlpsiR nba s x dec σs i p hne with hg0
  have hq_slice : q ∈ ((mPruneOf nba s x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (mlpsiR_val nba s x dec σs i p hne).symm
  have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := finalComp_sets_mergedEntry nba σ σs dec s x i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [mlpsiF_val, hg0]

omit [Fintype Q] in
/-- **Relocated left-child rank at `2j`:** the relocated pre-slice's rank at the
    left-child position `2j` is the fresh rank `poolSize + offset + j`. -/
lemma relocated_rank_leftChild_cs (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < ((mStep nba s x).comps i).arity) :
    (((mReloc nba s x).comps i).rank (Fin.castSucc ⟨2 * (j : ℕ), hpos⟩)).val
      = s.poolSize + s.offset i + (j : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hsplit : (s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨0, by omega⟩) :=
    MComponent.stepSplit_eq_of_val (s.comps i) ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      (j : ℕ) j.isLt ⟨0, by omega⟩ (by simp)
  have hvalL : ((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    rw [hsplit]
  have hrankL : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb
      ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).val
      = s.poolSize + s.offset i + (j : ℕ) := by
    have hp1 : ((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).1 = j := by
      rw [hsplit]
    unfold MComponent.stepRank
    rw [ite_eq_left hvalL]
    dsimp only
    rw [hp1]
  rw [show ((mReloc nba s x).comps i).rank (Fin.castSucc ⟨2 * (j : ℕ), hpos⟩)
      = StepState.relocatedRank (mStep nba s x) i (Fin.castSucc ⟨2 * (j : ℕ), hpos⟩) from rfl]
  rw [StepState.relocatedRank_castSucc, Fin.val_castLE]
  exact hrankL

omit [Fintype Q] in
/-- **Relocated left-child entry at `2j`:** the relocated pre-slice's entry at
    the left-child position `2j` is `⟨leftChild(j) \ Wᵢ, poolSize + offset + j⟩`. -/
lemma relocated_entry_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    ((mReloc nba s x).comps i).toPreSlice[2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hpos)
      = (⟨MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (j : ℕ)⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  have hset : ((mReloc nba s x).comps i).sets
      ⟨2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩
      = MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_sets_leftChild nba s x i j hpos
  rw [hset]
  have hstep : (mStep nba s x).comps i
      = MComponent.step nba (s.comps i) x (s.offset i) s.stepPool
        (by
          have h1 := s.offset_add_arity_le_total i
          change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
          omega) := rfl
  have harity : ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 := by rw [hstep]; rfl
  have hpos' : 2 * (j : ℕ) < ((mStep nba s x).comps i).arity := by rw [harity]; omega
  have hr : (((mReloc nba s x).comps i).rank
      ⟨2 * (j : ℕ), hpos⟩).val
      = s.poolSize + s.offset i + (j : ℕ) := by
    have hcast : (⟨2 * (j : ℕ), hpos⟩ : Fin (((mStep nba s x).comps i).arity + 1))
        = Fin.castSucc ⟨2 * (j : ℕ), hpos'⟩ := Fin.ext rfl
    have hr1 : (((mReloc nba s x).comps i).rank ⟨2 * (j : ℕ), hpos⟩).val
        = (((mReloc nba s x).comps i).rank (Fin.castSucc ⟨2 * (j : ℕ), hpos'⟩)).val :=
      congrArg (fun z => (((mReloc nba s x).comps i).rank z).val) hcast
    rw [hr1]
    exact relocated_rank_leftChild_cs nba s x i j hpos'
  rw [hr]

/-- **Rank floor (`≥k`) for the left-child group:** for `c.rank p ≥ k`, the
    `finalComp` rank of `mlpsiF p` is `≥ k` (given global density below `k`),
    using the fresh-rank / green-floor dichotomy at the left slot. -/
lemma mlpsiF_rank_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ ((finalComp nba s x dec σs i).rank (mlpsiF nba s x dec σs i p hne)).val := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hpos
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hne
  -- the survivor of the left slot and its pruned-rank ≥ k
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hset_L : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i) → e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  have hpr_ge_k : k ≤ ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r := by
    by_cases hcons : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
        = s.poolSize + s.offset i + (p : ℕ)
    · have hlt : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
      rw [hcons]; omega
    · have hdomc := consolidated_green_floor ps
        ⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
        he_mem_L hne huniq_L
        ((mPruneOf nba s x dec i).slice[aL]'haL_lt)
        (List.getElem_mem haL_lt) hset_L hcons
      omega
  -- merge spec + get bridge
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mlpsiF nba s x dec σs i p hne).val
      = σm.grp ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩ :=
    (mlpsiF_val nba s x dec σs i p hne).trans
      (mlpsiR_val nba s x dec σs i p hne)
  have hmem : ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      σm.grp i' = (mlpsiF nba s x dec σs i p hne).val →
      k ≤ ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r < mK nba s x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
          : Fin (mPruneOf nba s x dec i).slice.length) := Fin.ext hsingle.symm
      rw [show ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r
          = ((mPruneOf nba s x dec i).slice[
            (leftChild_survivor_pos nba s x dec i p hne).choose]'haL_lt).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm
      ⟨(mlpsiF nba s x dec σs i p hne).val, hgtop (mlpsiF nba s x dec σs i p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(mlpsiF nba s x dec σs i p hne).val, hgtop _⟩ k hmem
  rw [finalComp_rank_val, hget_me (mlpsiF nba s x dec σs i p hne)]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1

/-- **The left-child group's slot form:** `mlpsiF p` equals the merge-slot-map
    image of the survivor count at the left-child position `2p`. -/
lemma mlpsiF_slot_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiF nba s x dec σs i p hne).val
      = mergeSlotMapω
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm)
          ((((mReloc nba s x).comps i).toPreSlice.take (2 * (p : ℕ))).filter
            (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  let a := (leftChild_survivor_pos nba s x dec i p hne).choose
  let ha := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have ha_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[2 * (p : ℕ)]'hlen).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hpos
  have hneP' : (ps[2 * (p : ℕ)]'hlen).s.Nonempty := by rw [hset]; exact hne
  have ha_s' : ((prune ps).slice[a]'ha).s = (ps[2 * (p : ℕ)]'hlen).s :=
    ha_s.trans hset.symm
  have hcnt : a = ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps (toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i))
      (2 * (p : ℕ)) hlen hneP' a ha ha_s'
  have hcnt_len : ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length
      < (mPruneOf nba s x dec i).slice.length := by
    rw [← hcnt]; exact ha
  rw [mlpsiF_val]
  rw [mlpsiR_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt

/-- **Dense-rank bound for the left-child group:** `finalComp.rank (mlpsiF p)
    ≤ c.rank p`.  When the right child is empty, `prune_absorb_empty_rank_le`
    lets the left survivor inherit rank `≤ c.rank p`; when nonempty, the left
    survivor's pruned rank is the fresh rank `≥ poolSize`, which together with
    `c.rank p < poolSize ≤ domRank` forces the `<k`-merge singleton, and the
    merged/dense rank is bounded by `c.rank p` via the green-floor dichotomy. -/
lemma mlpsiF_rank_le_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((finalComp nba s x dec σs i).rank (mlpsiF nba s x dec σs i p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hposR : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 1 + 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have hentryR : (ps[1 + 2 * (p : ℕ)]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_rightChild nba s x i p hposR
  have hsetR : (ps[1 + 2 * (p : ℕ)]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p hposR
  have he_empty : ¬ (ps[1 + 2 * (p : ℕ)]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [relocated_preSlice_sets_leftChild nba s x i p hpos]; exact hne
  -- the absorbing survivor
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ))
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  -- identify the absorbing survivor with the canonical left survivor
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hset_L : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    hset_L
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hpr_le : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
      ≤ ((s.comps i).rank p : ℕ) := by
    have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
      have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
      rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
        ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
    have h1 : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := rfl
    calc ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := h1
      _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
      _ = e'.r := congrArg PreEntry.r hw_eq
      _ ≤ ((s.comps i).rank p : ℕ) := he'r
  -- now bound the finalComp rank via rankShift ≤ mergedEntry ≤ pruned rank
  rw [finalComp_rank_val]
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mlpsiR nba s x dec σs i p hne with hg0
  have hgetidx : ((mlpsiF nba s x dec σs i p hne
        : Fin (mergedSlices nba s x dec σs i).length))
      = (⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
    apply Fin.ext
    rw [mlpsiF_val, hg0]
  rw [hgetidx, mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0, hg0]
  calc rankShift (allRanks nba s x dec σs)
        (mergedEntry (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm) (mlpsiR nba s x dec σs i p hne)).r
      ≤ (mergedEntry (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm) (mlpsiR nba s x dec σs i p hne)).r :=
        rankShift_allRanks_le nba s x dec σs _
    _ ≤ ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r :=
        mergedEntry_rank_le_of_grp'
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm)
          ⟨aL, haL_lt⟩ (mlpsiR nba s x dec σs i p hne)
          (mlpsiR_val nba s x dec σs i p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) := hpr_le

/-- **Left-child `≥k` seam, root branch:** if `p` is a rank-tree root, `c.rank p
    ≥ k`, and the right child is empty, then
    `profileLEk k (rankProfile finalComp (mlpsiF p)) (rankProfile c p)`. -/
theorem mlpsiF_profileLEk_ge_root (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hpar : (s.comps i).parent p = none)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mlpsiF nba s x dec σs i p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p (mlpsiF nba s x dec σs i p hne)
    hpar hge (mlpsiF_rank_le_rank nba s x dec σs i p hne hrc_empty)

/-- **`mlpsiF p` lies left of `mhpsiFOr q`** for `p`'s parent `q` of rank `< k`:
    the left-child slot `2p` precedes the right-child slot `1 + 2q` (as `p < q`),
    and the `<k`-anchor at `q`'s survivor forces strict separation. -/
lemma mlpsiF_lt_mhpsiFOr_of_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiF nba s x dec σs i p hneP).val
      < (mhpsiFOr nba s x dec σs i dflt q).val := by
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hneQ]
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hposP : Jp < ((mReloc nba s x).comps i).arity := by rw [harity, hJp]; omega
  have hposQ : Jq < ((mReloc nba s x).comps i).arity := by rw [harity, hJq]; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hposP
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q hposQ
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- survivors and their count identifications
  have haP := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have haP_s' : ((prune ps).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (leftChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (leftChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- the anchor rank `< k`
  have hanchor : ((mPruneOf nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i q hneQ).choose]'haQ).r < mK nba s x dec := by
    have h1 := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≤ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
      ≤ (rightChild_survivor_pos nba s x dec i q hneQ).choose
    omega
  have hne_slot : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≠ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single
      ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ hanchor
      ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ heq
    have hs : ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
        = (rightChild_survivor_pos nba s x dec i q hneQ).choose := hsingle
    omega
  have hval : (mlpsiF nba s x dec σs i p hneP).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ := by
    exact (mlpsiF_val nba s x dec σs i p hneP).trans
      (mlpsiR_val nba s x dec σs i p hneP)
  have hvalQ : (mhpsiF nba s x dec σs i q hneQ).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    exact (mhpsiF_val nba s x dec σs i q hneQ).trans
      (mhpsiR_val nba s x dec σs i q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot

/-- **Left survivor's pruned rank `≤ c.rank p` when the right child is empty:**
    `prune_absorb_empty_rank_le` lets the left survivor inherit the empty right
    child's rank `≤ c.rank p`. -/
lemma mlpsiF_survivor_pruned_rank_le_empty (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((mPruneOf nba s x dec i).slice[(leftChild_survivor_pos nba s x dec i p hne).choose]'
      (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose).r
      ≤ ((s.comps i).rank p : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hposR : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 1 + 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have hentryR : (ps[1 + 2 * (p : ℕ)]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_rightChild nba s x i p hposR
  have hsetR : (ps[1 + 2 * (p : ℕ)]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p hposR
  have he_empty : ¬ (ps[1 + 2 * (p : ℕ)]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [relocated_preSlice_sets_leftChild nba s x i p hpos]; exact hne
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ))
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
    have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
    rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
      ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
  have h1 : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
      = ((prune ps).slice[aL]'haL_ps).r := rfl
  calc ((mPruneOf nba s x dec i).slice[(leftChild_survivor_pos nba s x dec i p hne).choose]'
        (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose).r
      = ((prune ps).slice[aL]'haL_ps).r := h1
    _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
    _ = e'.r := congrArg PreEntry.r hw_eq
    _ ≤ ((s.comps i).rank p : ℕ) := he'r

omit [Fintype Q] in
/-- **Window rank bound from the left slot:** every relocated-pre-slice entry
    strictly between `2p` and `2q+1` has rank `≥ c.rank p`.  (The left entry at
    `2p` itself is excluded; positions in `(2p, 2q+1)` are the right child of `p`
    or children of `j ∈ (p, q)`, all of rank `≥ c.rank p`.) -/
lemma mReloc_window_rank_ge_left (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (m : ℕ) (hm1 : 2 * (p : ℕ) < m) (hm2 : m < 1 + 2 * (q : ℕ))
    (hmlen : m < ((mReloc nba s x).comps i).toPreSlice.length) :
    ((s.comps i).rank p : ℕ) ≤ (((mReloc nba s x).comps i).toPreSlice[m]'hmlen).r := by
  rcases Nat.lt_or_ge m (1 + 2 * (p : ℕ)) with hlt | hge
  · -- m = 2p + 1 is impossible (m > 2p and m < 2p+1); so m ∈ (2p, 2p+1) empty
    omega
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · -- m = 1 + 2p: the right-child entry of p, rank = c.rank p
      have hm : m = 1 + 2 * (p : ℕ) := heq.symm
      subst hm
      have hposR : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by
        rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]
        have h2 := q.isLt
        have hpq : (p : ℕ) < (q : ℕ) :=
          RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
        omega
      have hentry := relocated_entry_rightChild nba s x i p hposR
      have hlen : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length]; exact hposR
      have hget : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'hmlen)
          = (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'hlen) := rfl
      rw [hget, hentry]
    · -- m > 1 + 2p: defer to the right-child window lemma
      exact mReloc_window_rank_ge nba s x i p q hpar m hgt hm2 hmlen

/-- **`mlpsiF`-window minimality:** for `k'` strictly between `mlpsiF p` and
    `mhpsiFOr q` (`q` = parent of `p`, rank `< k`), the `finalComp` rank at
    `mlpsiF p` is `≤` that at `k'`. -/
lemma mlpsiF_min_window (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∀ (k' : Fin (finalComp nba s x dec σs i).arity),
      (mlpsiF nba s x dec σs i p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (mhpsiFOr nba s x dec σs i dflt q).val →
      ((finalComp nba s x dec σs i).rank (mlpsiF nba s x dec σs i p hneP)).val
        ≤ ((finalComp nba s x dec σs i).rank k').val := by
  intro k' h1 h2
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hneQ] at h2
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q (by rw [harity]; omega)
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- p's survivor count
  have haP := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p (by rw [harity]; omega)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have haP_s' : ((prune ps).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (leftChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (leftChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- merge spec
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mlpsiF nba s x dec σs i p hneP).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ :=
    (mlpsiF_val nba s x dec σs i p hneP).trans
      (mlpsiR_val nba s x dec σs i p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (mPruneOf nba s x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (mPruneOf nba s x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (mlpsiF nba s x dec σs i p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (mhpsiF nba s x dec σs i q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (mhpsiF nba s x dec σs i q hneQ).val
        = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
          hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ :=
      (mhpsiF_val nba s x dec σs i q hneQ).trans
        (mhpsiR_val nba s x dec σs i q hneQ)
    rw [hv]
    congr 1
    apply Fin.ext
    exact hcntQ
  have hk'bound : (k' : ℕ) < σm.grpMax + 1 := hgtop k'
  obtain ⟨m', hm'⟩ := σm.grp_surj (k' : ℕ) (by omega)
  have hcnt_gt : ((ps.take Jp).filter (·.s.Nonempty)).length < (m' : ℕ) := by
    by_contra hle
    have hmono := σm.mono m' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
      (Nat.le_of_not_lt hle)
    rw [hm'] at hmono
    rw [hu_cnt] at h1
    omega
  have hcnt_lt' : (m' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
    by_contra hle
    have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ m'
      (Nat.le_of_not_lt hle)
    rw [hq_val] at h2
    omega
  have hB_win : ∀ (j : ℕ), Jp < j → j < Jq → ∀ hj : j < ps.length,
      ((s.comps i).rank p : ℕ) ≤ (ps[j]'hj).r :=
    fun j hj1 hj2 hj => mReloc_window_rank_ge_left nba s x i p q hpar j hj1 hj2 hj
  have hmem : ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      σm.grp i' = (k' : ℕ) → ((s.comps i).rank p : ℕ)
        ≤ ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    have hi1 : ((ps.take Jp).filter (·.s.Nonempty)).length < (i' : ℕ) := by
      by_contra hle
      have hmono := σm.mono i' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hu_cnt] at h1
      omega
    have hi2 : (i' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
      by_contra hle
      have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ i'
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hq_val] at h2
      omega
    exact prune_slice_rank_ge_between_slots ps hdisj ((s.comps i).rank p : ℕ) Jp Jq
      hlenP hlenQ (by omega) hneQ' hB_win i'.val i'.isLt hi1 hi2
  have hM1 : ((s.comps i).rank p : ℕ)
      ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(k' : ℕ), hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σm ⟨(k' : ℕ), hk'bound⟩ ((s.comps i).rank p : ℕ) hmem
  have hvu : (mergedEntry (mPruneOf nba s x dec i).slice σm
      ⟨(mlpsiF nba s x dec σs i p hneP).val, hgtop (mlpsiF nba s x dec σs i p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (mPruneOf nba s x dec i).slice σm
          ⟨(mlpsiF nba s x dec σs i p hneP).val, hgtop _⟩).r
        ≤ ((mPruneOf nba s x dec i).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
            haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
            ⟨(mlpsiF nba s x dec σs i p hneP).val, hgtop _⟩ hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          mlpsiF_survivor_pruned_rank_le_empty nba s x dec i p hneP hrc_empty
  rw [finalComp_rank_val, finalComp_rank_val]
  apply rankShift_mono
  rw [hget_me (mlpsiF nba s x dec σs i p hneP), hget_me k']
  exact le_trans hvu hM1

/-- **Left-child `≥k` seam, `parent < k` branch (RC-empty):** for `c.rank p ≥ k`
    with parent `q` of rank `< k` and empty right child,
    `profileLEk k (rankProfile finalComp (mlpsiF p)) (rankProfile c p)`. -/
theorem mlpsiF_profileLEk_ge_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mlpsiF nba s x dec σs i p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hψ_rank : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ((finalComp nba s x dec σs i).rank (mhpsiFOr nba s x dec σs i dflt j)).val
        ≤ ((s.comps i).rank j : ℕ) := by
    intro j hj
    rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)]
    exact mhpsiF_rank_le' nba s x dec σs i j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)
  have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      (finalComp nba s x dec σs i).parent (mhpsiFOr nba s x dec σs i dflt j)
        = Option.map (mhpsiFOr nba s x dec σs i dflt) ((s.comps i).parent j) :=
    fun j hj => mhpsiFOr_parent nba s x dec σs i hk kdom dflt hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this; omega
  have hu_lt : (mlpsiF nba s x dec σs i p hneP).val
      < (mhpsiFOr nba s x dec σs i dflt q).val :=
    mlpsiF_lt_mhpsiFOr_of_parent nba s x dec σs i hk kdom dflt p q hpar hqk hneP
  have hmin := mlpsiF_min_window nba s x dec σs i kdom dflt p q hpar hqk hneP hrc_empty
  have hge₁ : k ≤ ((finalComp nba s x dec σs i).rank
      (mlpsiF nba s x dec σs i p hneP)).val :=
    mlpsiF_rank_ge nba s x dec σs i hk kdom hdense p hneP hge
  have hle₁ : ((finalComp nba s x dec σs i).rank
      (mlpsiF nba s x dec σs i p hneP)).val ≤ ((s.comps i).rank p : ℕ) :=
    mlpsiF_rank_le_rank nba s x dec σs i p hneP hrc_empty
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p q
    (mlpsiF nba s x dec σs i p hneP) (mhpsiFOr nba s x dec σs i dflt)
    hψ_rank hψ_parent h_parent_stays hqk hge hge₁ hle₁ hu_lt hmin

/-- **Left-child `≥k` seam (all branches, `hneP`-free):** for `c.rank p ≥ k`
    with a nonempty weakened left child,
    `profileLEk k (rankProfile finalComp (mlpsiF p)) (rankProfile c p)`.
    Root case uses the dense-rank bound from `prune_absorb_empty_rank_le`;
    parent branches reuse the generic regime lemmas at the left slot `J = 2p`. -/
theorem mlpsiF_profileLEk_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mlpsiF nba s x dec σs i p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  obtain ⟨a0, ha0, _, _⟩ := leftChild_survivor_pos nba s x dec i p hne
  have hm : 0 < (mPruneOf nba s x dec i).slice.length := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · -- root branch: dense-rank bound from the absorb/green-floor dichotomy
    exact mlpsiF_profileLEk_ge_root nba s x dec σs i p hne hrc_empty hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact mlpsiF_profileLEk_ge_parent nba s x dec σs i hk kdom hdense dlt p q hq.symm hqk
        hne hrc_empty hge
    · rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
          = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hq.symm]
      have hq_ge : k ≤ ((s.comps i).rank q : ℕ) := Nat.le_of_not_lt hqk
      let σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
        σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
      let ωs : SlotMap (prune ((mReloc nba s x).comps i).toPreSlice).slice k :=
        mergeSlotMap σm hk
      let J := 2 * (p : ℕ)
      have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
      have hJ : J < ((mReloc nba s x).comps i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length, harity]; omega
      have hposJ : J < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
      have hJset : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s
          = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
        relocated_preSlice_sets_leftChild nba s x i p hposJ
      have hJne : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s.Nonempty := by
        rw [hJset]; exact hne
      have hJp₁ : 2 * (p : ℕ) ≤ J := by omega
      have hJp₂ : J ≤ 2 * (p : ℕ) + 1 := by omega
      have hωlt : ∀ m : ℕ, m < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length →
          ωs.ω m < (finalComp nba s x dec σs i).arity := by
        intro m hm_len
        change mergeSlotMapω σm m < _
        exact mhpsiF_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
      have hDlen : (finalComp nba s x dec σs i).arity
          = (finalComp nba s x dec σs i).toPreSlice.length :=
        (MComponent.toPreSlice_length _).symm
      have hrk : ∀ i' : Fin (finalComp nba s x dec σs i).arity,
          ((finalComp nba s x dec σs i).rank i' : ℕ)
            = ((finalComp nba s x dec σs i).toPreSlice.get
                ⟨i'.val, (by rw [← hDlen]; exact i'.isLt)⟩).r := by
        intro i'
        exact (finalComp_toPreSlice_get_rank nba s x dec σs i i'
          (by rw [MComponent.toPreSlice_length]; exact i'.isLt)).symm
      have hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k →
          ((finalComp nba s x dec σs i).rank (mhpsiFOr nba s x dec σs i dlt j)).val
            ≤ ((s.comps i).rank j : ℕ) := by
        intro j hj
        rw [mhpsiFOr_of_nonempty nba s x dec σs i dlt j
          (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)]
        exact mhpsiF_rank_le' nba s x dec σs i j _
      have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          (finalComp nba s x dec σs i).parent (mhpsiFOr nba s x dec σs i dlt j)
            = Option.map (mhpsiFOr nba s x dec σs i dlt) ((s.comps i).parent j) :=
        fun j hj => mhpsiFOr_parent nba s x dec σs i hk kdom dlt hj
      have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
          ((s.comps i).rank q' : ℕ) < k := by
        intro j hj q' hq'
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
        rw [Fin.lt_def] at this; omega
      have hclassify : ∀ (z : ℕ)
          (hz : z < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
          ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r < k →
          (∃ m : Fin (s.comps i).arity,
            ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r
              = ((s.comps i).rank m : ℕ))
          ∨ s.poolSize ≤ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r := by
        intro z hz hlt
        exact mPruneOf_pruned_lt_domRank_origin nba s x dec i k kdom _
          (List.mem_map.mpr ⟨_, List.getElem_mem hz, rfl⟩) hlt
      have hpre_lt_k : ∀ j' : Fin (finalComp nba s x dec σs i).arity,
          ((finalComp nba s x dec σs i).rank j').val < k →
          ∃ (l : ℕ) (hl : l < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
            ωs.ω l = (j' : ℕ) ∧
            ((prune ((mReloc nba s x).comps i).toPreSlice).slice.get ⟨l, hl⟩).r < k := by
        intro j' hj'
        obtain ⟨l, hl, hgrp, hr⟩ := mhpsiF_slot_prelude nba s x dec σs i hk hdense hm j' hj'
        refine ⟨l, hl, ?_, hr⟩
        change mergeSlotMapω σm l = _
        rw [show mergeSlotMapω σm l = σm.grp ⟨l, hl⟩ from by
          unfold mergeSlotMapω; rw [dite_eq_left hl]]
        exact hgrp
      have hslot_ω : (mlpsiF nba s x dec σs i p hne).val
          = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take J).filter (·.s.Nonempty)).length :=
        mlpsiF_slot_eq nba s x dec σs i hm p hne
      have hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
          (mhpsiFOr nba s x dec σs i dlt j').val
            = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take (1 + 2 * (j':ℕ))).filter
                (·.s.Nonempty)).length := by
        intro j' hj'
        rw [mhpsiFOr_of_nonempty nba s x dec σs i dlt j'
          (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j' hj')]
        exact mhpsiF_slot_eq nba s x dec σs i hm j' _
      have h_inj : ∀ (a b : ℕ)
          (ha : a < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length)
          (hb : b < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length), a ≠ b →
          ((prune ((mReloc nba s x).comps i).toPreSlice).slice[a]'ha).r
            ≠ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[b]'hb).r :=
        ranks_injective_of_map_nodup (prune_ranks_nodup _
          (toPreSlice_ranks_nodup ((mReloc nba s x).comps i)))
      rcases RankTuple.chain_descent_lt_split (s.comps i).toRankTuple k q hq_ge with
          ⟨t₀, child, ht₀_ge, ht₀_k, hexcl_t₀, hchild_ge, hchild_lt, hchild_par, hchild_k,
            hchild_chain⟩ | hall_ge
      · exact gek_regime_gap_mod nba s x dec i k (finalComp nba s x dec σs i).toRankTuple
          p q t₀ child (mlpsiF nba s x dec σs i p hne) J kdom h_inj ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mhpsiF_bundle_D_le nba s x dec σs i hm)
          (mhpsiFOr nba s x dec σs i dlt) hψ_rank hψ_parent h_parent_stays hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (mlpsiF_rank_ge nba s x dec σs i hk kdom hdense p hne hge) hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact gek_regime_all_ge_mod nba s x dec i k (finalComp nba s x dec σs i).toRankTuple
          p q (mlpsiF nba s x dec σs i p hne) J ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mhpsiF_bundle_D_le nba s x dec σs i hm) hq.symm hall_ge hge hslot_ω hJ hJne hJp₁ hJp₂

/-- **Left-child `≥k` seam, `hneP`-free (both RC cases).**  For an accepting
    successor `q ∈ leftChild p \ Wᵢ` and `c.rank p ≥ k`,
    `profileLEk k (rankProfileOf finalComp q) (rankProfile c p)`:
    if the right child is nonempty, route through `mhpsiF p`; if empty, the left
    survivor absorbs the empty right-child entry (`mlpsiF_profileLEk_ge`). -/
theorem leftChild_profileLEk_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (finalComp nba s x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    profileLEk k
      (RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty := ⟨q, hq, hqW⟩
  by_cases hrc : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
  · exact mhpsiF_profileLEk_ge_leftChild nba s x dec σs i hk kdom hdense dlt p hrc hge q hqt hq hqW
  · -- RC empty: q lies in the mlpsiF group; rewrite to the group profile.
    have hqset : q ∈ (finalComp nba s x dec σs i).sets (mlpsiF nba s x dec σs i p hne) :=
      mlpsiF_subset nba s x dec σs i p hne ⟨hq, hqW⟩
    have hprof : RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt
        = RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
          (mlpsiF nba s x dec σs i p hne) :=
      RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba s x dec σs i).toRankTuple)
        q hqt (mlpsiF nba s x dec σs i p hne) hqset
    rw [hprof]
    exact mlpsiF_profileLEk_ge nba s x dec σs i hk kdom hdense dlt p hne hrc hge

/-- **One-step successor monotonicity, `≥k` case** (right child derives `hneP`
    from `u(n+1)`; left child given `hneP`). -/
lemma step_profile_mono_succ_of_rank_ge (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hge : k ≤ (((mRun nba σs dec (mInit nba σ) w n).comps i).rank p : ℕ))
    (hu : u (n + 1) ∈ MComponent.reducedSucc nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)) :
    profileLEk k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      (RankTuple.rankProfile (((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple) p) := by
  have huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (n + 1))
  by_cases hacc : u (n + 1) ∈ nba.accept
  · have hl : u (n + 1) ∈ MComponent.leftChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) := ⟨hu, hacc⟩
    obtain ⟨h, heq⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt n
    rw [heq]
    exact leftChild_profileLEk_ge nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i
      hk kdom hdense dlt p hge (u (n + 1)) h hl huW
  · have hr : u (n + 1) ∈ MComponent.rightChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) := ⟨hu, hacc⟩
    have hneP : (MComponent.rightChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)
        \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).Nonempty :=
      ⟨u (n + 1), hr, huW⟩
    rw [profileAtGlobal_succ_eq_rightChild nba σ σs dec w u i hstart hrun hprt n p hneP hr huW]
    exact mhpsiF_profileLEk_ge nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i
      hk kdom hdense dlt p hneP hge

/-- **Full one-step successor monotonicity** (`<k` + `≥k`), `hneP`-free: the
    right-child case derives nonemptiness from the tracked successor; the
    accepting case uses the `hneP`-free left-child seam `leftChild_profileLEk_ge`. -/
lemma step_profile_mono_succ (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hu : u (n + 1) ∈ MComponent.reducedSucc nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)) :
    profileLEk k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      (RankTuple.rankProfile (((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple) p) := by
  by_cases hpk : (((mRun nba σs dec (mInit nba σ) w n).comps i).rank p : ℕ) < k
  · exact step_profile_mono_succ_of_rank_lt nba σ σs dec w u i hstart hrun hprt n k
      hk kdom dlt p hpk hu
  · exact step_profile_mono_succ_of_rank_ge nba σ σs dec w u i hstart hrun hprt n k
      hk kdom hdense dlt p (Nat.le_of_not_lt hpk) hu

/-- **Unconditional global-dense `hmono`:** the per-step successor monotonicity
    `hstep_mono` is discharged by `step_profile_mono_succ`, so the run's global
    rank-profile is `profileLEk k`-monotone from time `N` onward, given the
    per-step domination/density data. -/
theorem hmono_global_of_dense (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (k N : ℕ)
    (hk : ∀ n, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n, k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n v, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity) :
    ∀ m, profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (N + m))
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt N) := by
  apply hmono_global nba σ σs dec w u i hstart hrun hprt k N
  intro n p hp
  exact step_profile_mono_succ nba σ σs dec w u i hstart hrun hprt n k
    (hk n) (kdom n) (hdense n) (dlt n) p hp

/-- **Modular Step 2 (profile stabilization) from eventual dense data:** given the
    per-step domination/domain/density data from threshold `M` on, the global
    profile's `k`-cut is eventually constant.  Consumes `step_profile_mono_succ`
    (Step 1) + the generic `profile_stabilizes`. -/
theorem profileAtGlobal_stabilizes_of_dense (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity) :
    ∃ i₀, ∀ n ≥ i₀,
      profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
  apply profileAtGlobal_stabilizes nba σ σs dec w u i hstart hrun hprt k M
  intro n hn
  exact hmono_step_global nba σ σs dec w u i hstart hrun hprt k n
    (fun p hp => step_profile_mono_succ nba σ σs dec w u i hstart hrun hprt n k
      (hk n hn) (kdom n hn) (hdense n hn) (dlt n) p hp)

/-- **Modular C1:** along a run that visits tuple `i` (`hprt`) and is accepting
    infinitely often, the run visits a left child of tuple `i` infinitely often.
    Modular analogue of `accepting_run_visits_leftChild_inf_treeσ`, using the
    relocate-aware `MComponent` directly (no `toComponent`). -/
lemma mRun_visits_leftChild_inf (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ᶠ n in Filter.atTop,
      ∃ j : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity,
        u (n + 1) ∈ MComponent.leftChild nba
          ((mRun nba σs dec (mInit nba σ) w n).comps i) j (w n) := by
  refine hinf.mono ?_
  intro n hn
  have htrack := (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  have himg : u (n + 1) ∈ nba.setImage
      ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt (w n) := by
    rw [LTS.mem_setImage]
    exact ⟨u n, htrack, hrun n⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((mRun nba σs dec (mInit nba σ) w n).comps i) (w n)] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨j, hj⟩ := himg
  exact ⟨j, ⟨hj, hn⟩⟩

/-- **Rank floor (`≥k`) for the left-child group from a pool bound:** if
    `k ≤ poolSize` then the `finalComp` rank of `mlpsiF p` is `≥ k` (the left
    fresh rank is `poolSize + offset + p ≥ k`, or the green floor applies). -/
lemma mlpsiF_rank_ge_of_pool (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hpool : k ≤ s.poolSize) :
    k ≤ ((finalComp nba s x dec σs i).rank (mlpsiF nba s x dec σs i p hne)).val := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hpos
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hne
  -- the survivor of the left slot and its pruned-rank ≥ k
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hset_L : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i) → e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  have hpr_ge_k : k ≤ ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r := by
    by_cases hcons : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
        = s.poolSize + s.offset i + (p : ℕ)
    · rw [hcons]; omega
    · have hdomc := consolidated_green_floor ps
        ⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
        he_mem_L hne huniq_L
        ((mPruneOf nba s x dec i).slice[aL]'haL_lt)
        (List.getElem_mem haL_lt) hset_L hcons
      omega
  -- merge spec + get bridge
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mlpsiF nba s x dec σs i p hne).val
      = σm.grp ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩ :=
    (mlpsiF_val nba s x dec σs i p hne).trans
      (mlpsiR_val nba s x dec σs i p hne)
  have hmem : ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      σm.grp i' = (mlpsiF nba s x dec σs i p hne).val →
      k ≤ ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r < mK nba s x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
          : Fin (mPruneOf nba s x dec i).slice.length) := Fin.ext hsingle.symm
      rw [show ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r
          = ((mPruneOf nba s x dec i).slice[
            (leftChild_survivor_pos nba s x dec i p hne).choose]'haL_lt).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm
      ⟨(mlpsiF nba s x dec σs i p hne).val, hgtop (mlpsiF nba s x dec σs i p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(mlpsiF nba s x dec σs i p hne).val, hgtop _⟩ k hmem
  rw [finalComp_rank_val, hget_me (mlpsiF nba s x dec σs i p hne)]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1

/-- **Step 3/4 key rank fact:** at a tracked accepting-left visit (the run
    successor `u (n+1)` lies in a left child of tuple `i`), the global profile's
    `k`-cut last rank at `n+1` is `≥ k`, provided `k ≤ poolSize`.  The successor
    sits in the `mlpsiF` group (fresh rank `poolSize+offset+p ≥ k`, or green
    floor `≥ domRank ≥ k`), whose `finalComp` rank is the last profile element. -/
lemma mRun_left_visit_kcutLast_ge (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) {k : ℕ}
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (hpool : k ≤ (mRun nba σs dec (mInit nba σ) w n).poolSize)
    {p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity}
    (hl : u (n + 1) ∈ MComponent.leftChild nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n))
    (huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i) :
    k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
  let S := mRun nba σs dec (mInit nba σ) w n
  have hne : (MComponent.leftChild nba (S.comps i) p (w n)
      \ Relocate.Wi σ (mStep nba S (w n)).comps i).Nonempty := ⟨u (n + 1), hl, huW⟩
  -- the successor's profile is the mlpsiF group profile
  obtain ⟨h, heq⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt n
  have hqset : u (n + 1) ∈ (finalComp nba S (w n) dec σs i).sets
      (mlpsiF nba S (w n) dec σs i p hne) :=
    mlpsiF_subset nba S (w n) dec σs i p hne ⟨hl, huW⟩
  have hprof : RankTuple.rankProfileOf (finalComp nba S (w n) dec σs i).toRankTuple
        (u (n + 1)) h
      = RankTuple.rankProfile (finalComp nba S (w n) dec σs i).toRankTuple
        (mlpsiF nba S (w n) dec σs i p hne) :=
    RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba S (w n) dec σs i).toRankTuple)
      (u (n + 1)) h (mlpsiF nba S (w n) dec σs i p hne) hqset
  -- the last element is the group's rank, ≥ k
  have hlast : ((RankTuple.rankProfile (finalComp nba S (w n) dec σs i).toRankTuple
        (mlpsiF nba S (w n) dec σs i p hne)).getLast?).getD 0
      = ((finalComp nba S (w n) dec σs i).rank (mlpsiF nba S (w n) dec σs i p hne)).val := by
    rw [RankTuple.rankProfile_last]
    simp
  have hge : k ≤ ((finalComp nba S (w n) dec σs i).rank
      (mlpsiF nba S (w n) dec σs i p hne)).val :=
    mlpsiF_rank_ge_of_pool nba S (w n) dec σs i hk kdom hdense p hne hpool
  -- some element ≥ k, hence kcutLast ≥ k
  rw [heq, hprof]
  apply kcutLast_ge_of_exists_ge
  refine ⟨((finalComp nba S (w n) dec σs i).rank
      (mlpsiF nba S (w n) dec σs i p hne)).val, ?_, hge⟩
  have hl2 := RankTuple.rankProfile_last (finalComp nba S (w n) dec σs i).toRankTuple
    (mlpsiF nba S (w n) dec σs i p hne)
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  rw [hys]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **Modular Step 3/4:** after the global profile's `k`-cut stabilizes (from
    `i₀`), the last rank of the cut is `≥ k` at every `n ≥ i₀`, given the
    eventual domination/domain/density/pool data and C1 (the accepting run visits
    left children i.o.).  Assembles `mRun_left_visit_kcutLast_ge` with the
    generic `profile_eq_of_profileEqk_of_kcutLast_lt`. -/
theorem mRun_step3_4 (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ)
    (hstable : ∀ n ≥ i₀,
      profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (hk : ∀ n ≥ i₀, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n ≥ i₀,
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (hpool : ∀ n ≥ i₀, k ≤ (mRun nba σs dec (mInit nba σ) w n).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ n ≥ i₀, k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
  intro n hn
  by_contra hcontra
  have hlt : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) < k := by
    omega
  -- constancy of the whole profile from `n` on
  have hconst : ∀ j ≥ n,
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt j
        = profileAtGlobal nba σ σs dec w u i hstart hrun hprt n := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'_i₀ : i₀ ≤ j' := Nat.le_trans hn hj'
      have hstab := hstable j' hj'_i₀
      have hlt_j' : kcutLast k
          (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j') < k := by
        rw [ih]; exact hlt
      have hthis := profile_eq_of_profileEqk_of_kcutLast_lt hstab hlt_j'
      rw [← hthis, ih]
  -- C1: an accepting (left) visit at some j ≥ n
  have h_visits : ∃ j ≥ n, ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w j).comps i).arity,
      u (j + 1) ∈ MComponent.leftChild nba
        ((mRun nba σs dec (mInit nba σ) w j).comps i) p (w j) := by
    have hfreq := mRun_visits_leftChild_inf nba σ σs dec w u i hstart hrun hprt hinf
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨j, hj_ge, hj_visit⟩ := hfreq n
    exact ⟨j, hj_ge, hj_visit⟩
  obtain ⟨j, hj_ge_n, p, hj_lc⟩ := h_visits
  have hj_i₀ : i₀ ≤ j := Nat.le_trans hn hj_ge_n
  have huW : u (j + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w j) (w j)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (j + 1))
  have hge_j1 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (j + 1)) :=
    mRun_left_visit_kcutLast_ge nba σ σs dec w u i hstart hrun hprt (hk j hj_i₀)
      (kdom j hj_i₀) (hdense j hj_i₀) (hpool j hj_i₀) hj_lc huW
  rw [hconst (j + 1) (by omega)] at hge_j1
  omega

/-- **Modular Steps 2+3+4 from eventual dense data:** there is an `i₀` past which
    the global profile's `k`-cut is stable AND its last rank is `≥ k`.  Composes
    `profileAtGlobal_stabilizes_of_dense` (Step 2) with `mRun_step3_4`. -/
theorem mRun_step3_4_of_dense (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (hpool : ∀ n, M ≤ n → k ≤ (mRun nba σs dec (mInit nba σ) w n).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ i₀, ∀ n ≥ i₀,
      k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
  obtain ⟨i₁, hstab⟩ := profileAtGlobal_stabilizes_of_dense nba σ σs dec w u i
    hstart hrun hprt k M hk kdom hdense dlt
  refine ⟨max i₁ M, fun n hn =>
    mRun_step3_4 nba σ σs dec w u i hstart hrun hprt k (max i₁ M)
      (fun m hm => hstab m (by omega)) (fun m hm => hk m (by omega))
      (fun m hm => kdom m (by omega)) (fun m hm => hdense m (by omega))
      (fun m hm => hpool m (by omega)) hinf n hn⟩

/-- **Density of `allRanks` below `k` from `k ≤ mK`:** if `k ≤ mK` then no rank
    `< k` is an event, so every `v < k` is present (`allRanks_dense_below_of_no_events`).
    This discharges the Step-1 `hdense` input from the event bound `hk`. -/
lemma allRanks_dense_below_of_mK (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {n k : ℕ}
    (hn : 0 < n) (hrB : k < (mState nba σ σs w n).stepPool + σ.m)
    (hk : k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q)) :
    ∀ v < k, v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs := by
  apply allRanks_dense_below_of_no_events nba σ σs w hn hrB hk
  intro v hv hmem
  have := mK_le_of_mem_events nba (mState nba σ σs w n) (w n) (ambientDec Q) hmem
  omega

/-- **Modular Steps 2+3+4 from an event bound `k ≤ mK`:** as
    `mRun_step3_4_of_dense` but the density input `hdense` is derived from the
    event bound `hk` (`allRanks_dense_below_of_mK`), so only the eventual
    `hk`/`kdom`/`hpool`/`hinf` remain. -/
theorem mRun_step3_4_of_mK (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hrB : ∀ n, M ≤ n → k < (mState nba σ σs w n).stepPool + σ.m)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank)
    (dlt : ∀ n, Fin (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity)
    (hpool : ∀ n, M ≤ n → k ≤ (mState nba σ σs w n).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ i₀, ∀ n ≥ i₀,
      k ≤ kcutLast k (profileAtGlobal nba σ σs (ambientDec Q) w u i hstart hrun hprt n) := by
  apply mRun_step3_4_of_dense nba σ σs (ambientDec Q) w u i hstart hrun hprt k M
    hk kdom _ dlt hpool hinf
  intro n hn v hv
  exact allRanks_dense_below_of_mK nba σ σs w (by omega) (hrB n hn) (hk n hn) v hv

omit [Fintype Q] in
/-- **`hinf` for the accepting run:** the accepting run visits accepting states
    infinitely often at the successor index.  Discharges the `hinf` input of
    `mRun_step3_4_of_mK` when `u = acceptingRun`. -/
lemma acceptingRun_inf_accept_succ (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ∃ᶠ n in Filter.atTop, acceptingRun nba w haccept (n + 1) ∈ nba.accept := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨k, hk_ge, hk_acc⟩ :=
    (Filter.frequently_atTop.mp (acceptingRun_inf_accept nba w haccept)) (N + 1)
  refine ⟨k - 1, ?_, ?_⟩
  · omega
  · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    rw [hk1]; exact hk_acc

/-- **`kdom` from the event bound:** if `k ≤ mK` and `k` is below the `A = ∅`
    sentinel `2|Q|+1`, then `k ≤ tuple i`'s dominating rank (either `pruneA ≠ []`
    and `mK ≤ domRank`, or `pruneA = []` and `domRank` is the sentinel). -/
lemma mK_domRank_ge (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec) (hkbound : k < 2 * Fintype.card Q + 1) :
    k ≤ (mPruneOf nba s x dec i).domRank := by
  by_cases hA : pruneA ((mReloc nba s x).comps i).toPreSlice = []
  · have hdr : (mPruneOf nba s x dec i).domRank = 2 * Fintype.card Q + 1 := by
      change (prune ((mReloc nba s x).comps i).toPreSlice).domRank = _
      rw [prune_domRank', hA]
      rfl
    rw [hdr]; omega
  · exact le_trans hk (mK_le_mPruneOf_domRank nba s x dec i hA)

/-- **Modular regime-kill core (`regkill_m_lt_k` port):** if the `k`-cut has
    stabilized from `i₀` and the pool is `< k` at some late `j₀ ≥ i₀ ≥ 1`, then
    the `k`-cut last rank is `< k` at *every* late step.  The run's position rank
    at `j₀` is `< (mRun j₀).poolSize < k` (`finalComp_rank_lt_pool`), so the whole
    old profile is `< k`; constancy carries this everywhere. -/
lemma mRun_regkill_kcutLast_lt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ)
    (hstable : ∀ n ≥ i₀,
      profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (j₀ : ℕ) (hj₀ : i₀ ≤ j₀)
    (hj₀pool : (mRun nba σs dec (mInit nba σ) w j₀).poolSize < k) :
    ∀ n ≥ i₀, kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) < k := by
  have hstep : ∀ n, i₀ ≤ n → kcut k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) :=
    fun n hn => hstable n hn
  have hconst : ∀ (d n : ℕ), i₀ ≤ n → kcut k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + d)) := by
    intro d
    induction d with
    | zero => intro n _; rfl
    | succ d ih =>
      intro n hn
      rw [Nat.add_succ, hstep n hn, ih (n + 1) (by omega)]
      rw [show (n + 1) + d = n + d + 1 from by omega]
  have hto : ∀ n ≥ i₀, kcut k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j₀) := by
    intro n hn
    rcases Nat.lt_or_ge n j₀ with hlt | hge
    · have h1 : n + (j₀ - n) = j₀ := by omega
      rw [hconst (j₀ - n) n hn, h1]
    · have h1 : j₀ + (n - j₀) = n := by omega
      rw [hconst (n - j₀) j₀ hj₀, h1]
  obtain ⟨pos, _hidx, hprof⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt j₀
  have hrank_lt : (((mRun nba σs dec (mInit nba σ) w j₀).comps i).rank pos).val < k := by
    have hlt := (((mRun nba σs dec (mInit nba σ) w j₀).comps i).rank pos).isLt
    omega
  have hlt : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j₀) < k := by
    rw [hprof]
    exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt pos hrank_lt
  intro n hn
  rw [kcutLast_eq_of_profileEqk (hto n hn)]
  exact hlt

/-- **Profile transport of the RC `mhpsiFOr` group below `k`** (faithful
    `hpsiσ_rankProfile_eq` analogue): if `c.rank p < k`, the global-rank profile
    of `mhpsiFOr dlt p` in `finalComp` equals the old profile of `p`.  Proven by
    strong induction on `c.rank p`, using `mhpsiFOr_parent` (parent transport) and
    `mhpsiF_finalComp_rank_eq` (rank value transport). -/
lemma mhpsiFOr_rankProfile_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity) :
    ∀ (p : Fin (s.comps i).arity), ((s.comps i).rank p : ℕ) < k →
      RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiFOr nba s x dec σs i dlt p)
      = RankTuple.rankProfile (s.comps i).toRankTuple p := by
  intro p
  suffices H : ∀ (n : ℕ) (p : Fin (s.comps i).arity), ((s.comps i).rank p : ℕ) = n →
      ((s.comps i).rank p : ℕ) < k →
      RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiFOr nba s x dec σs i dlt p)
      = RankTuple.rankProfile (s.comps i).toRankTuple p from
    H _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn hjk
    have hne_p := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hjk
    have hpsi_p : mhpsiFOr nba s x dec σs i dlt p = mhpsiF nba s x dec σs i p hne_p :=
      mhpsiFOr_of_nonempty nba s x dec σs i dlt p hne_p
    have hrank_p : ((finalComp nba s x dec σs i).rank
        (mhpsiFOr nba s x dec σs i dlt p)).val = ((s.comps i).rank p : ℕ) := by
      rw [hpsi_p]
      exact mhpsiF_finalComp_rank_eq nba s x dec σs i hk kdom hdense p hne_p hjk
    cases hpar : (s.comps i).parent p with
    | none =>
      rw [RankTuple.rankProfile_root (s.comps i).toRankTuple hpar,
        RankTuple.rankProfile_root (finalComp nba s x dec σs i).toRankTuple
          (by rw [mhpsiFOr_parent nba s x dec σs i hk kdom dlt hjk, hpar]; rfl)]
      rw [hrank_p]
    | some q =>
      have hqk : ((s.comps i).rank q : ℕ) < k := by
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hpar
        rw [Fin.lt_def] at this; omega
      have hqlt : ((s.comps i).rank q : ℕ) < n := by
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hpar
        rw [Fin.lt_def] at this; omega
      have hparent : (finalComp nba s x dec σs i).parent
          (mhpsiFOr nba s x dec σs i dlt p) = some (mhpsiFOr nba s x dec σs i dlt q) := by
        rw [mhpsiFOr_parent nba s x dec σs i hk kdom dlt hjk, hpar]; rfl
      rw [RankTuple.rankProfile_cons_parent (finalComp nba s x dec σs i).toRankTuple hparent,
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar,
        ih ((s.comps i).rank q : ℕ) hqlt q rfl hqk, hrank_p]

/-- **`mlpsiF p` lies left of `mhpsiFOr q`** for `p ≤ q` of rank `< k`:
    the left-child slot `2p` precedes the right-child slot `1 + 2q` (as `p ≤ q`),
    and the `<k`-anchor at `q`'s survivor forces strict separation. -/
lemma mlpsiF_lt_mhpsiFOr_of_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpq : p ≤ q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiF nba s x dec σs i p hneP).val
      < (mhpsiFOr nba s x dec σs i dflt q).val := by
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hneQ]
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpqn : (p : ℕ) ≤ (q : ℕ) := hpq
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hposP : Jp < ((mReloc nba s x).comps i).arity := by rw [harity, hJp]; omega
  have hposQ : Jq < ((mReloc nba s x).comps i).arity := by rw [harity, hJq]; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hposP
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q hposQ
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- survivors and their count identifications
  have haP := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have haP_s' : ((prune ps).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (leftChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (leftChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- the anchor rank `< k`
  have hanchor : ((mPruneOf nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i q hneQ).choose]'haQ).r < mK nba s x dec := by
    have h1 := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≤ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
      ≤ (rightChild_survivor_pos nba s x dec i q hneQ).choose
    omega
  have hne_slot : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≠ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single
      ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ hanchor
      ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ heq
    have hs : ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
        = (rightChild_survivor_pos nba s x dec i q hneQ).choose := hsingle
    omega
  have hval : (mlpsiF nba s x dec σs i p hneP).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ := by
    exact (mlpsiF_val nba s x dec σs i p hneP).trans
      (mlpsiR_val nba s x dec σs i p hneP)
  have hvalQ : (mhpsiF nba s x dec σs i q hneQ).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    exact (mhpsiF_val nba s x dec σs i q hneQ).trans
      (mhpsiR_val nba s x dec σs i q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot

/-- **Left-visit strict profile decrease (core of regime-kill Case B):** at a
    state `S`/symbol `x`, for claimer `p ≤ q` with `(S.comps i).rank q < k`, the
    `mlpsiF p` profile is strictly `profileLT`-smaller than the `mhpsiFOr q`
    profile in `finalComp S x`.  From the strict slot order + `rp_idx`. -/
lemma mRun_left_visit_profileLT (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (S : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba S x dec)
    (kdom : k ≤ (mPruneOf nba S x dec i).domRank)
    (dlt : Fin (finalComp nba S x dec σs i).arity)
    (p q : Fin (S.comps i).arity) (hpq : p ≤ q)
    (hqk : ((S.comps i).rank q : ℕ) < k)
    (hne_p : (MComponent.leftChild nba (S.comps i) p x
      \ Relocate.Wi σ (mStep nba S x).comps i).Nonempty) :
    profileLT
      (RankTuple.rankProfile (finalComp nba S x dec σs i).toRankTuple
        (mlpsiF nba S x dec σs i p hne_p))
      (RankTuple.rankProfile (finalComp nba S x dec σs i).toRankTuple
        (mhpsiFOr nba S x dec σs i dlt q)) :=
  (RankTuple.rp_idx ((finalComp nba S x dec σs i).toRankTuple)).mp
    (mlpsiF_lt_mhpsiFOr_of_le nba S x dec σs i hk kdom dlt p q hpq hqk hne_p)

/-- **Regime kill (`poolSize_ge_k_eventually`, faithful):** given the eventual
    event/domain/density data and C1, the pool is eventually `≥ k`.  By
    contradiction: if `pool < k` late, the regkill core gives `kcutLast < k`
    everywhere late; at a late accepting left visit the new `mlpsiF` group sits
    strictly left of the transported `mhpsiF` position, so `rp_idx` gives
    `profileLT (profileAtGlobal (j+1)) (profileAtGlobal j)`, contradicting the
    stability forced by `kcutLast < k`. -/
theorem mRun_poolSize_ge_k_eventually (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ N, ∀ n ≥ N, k ≤ (mRun nba σs dec (mInit nba σ) w n).poolSize := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hstab⟩ := profileAtGlobal_stabilizes_of_dense nba σ σs dec w u i
    hstart hrun hprt k M hk kdom hdense dlt
  obtain ⟨j₀, hj₀B, hj₀pool⟩ := hcon (max i₁ (max M 1))
  have hj₀_i₁ : i₁ ≤ j₀ := le_trans (le_max_left _ _) hj₀B
  have hreg := mRun_regkill_kcutLast_lt nba σ σs dec w u i hstart hrun hprt k i₁
    hstab j₀ hj₀_i₁ hj₀pool
  have hvis := mRun_visits_leftChild_inf nba σ σs dec w u i hstart hrun hprt hinf
  rw [Filter.frequently_atTop] at hvis
  obtain ⟨j, hjB, p, hj_lc⟩ := hvis (max i₁ (max M 1))
  have hj_i₁ : i₁ ≤ j := le_trans (le_max_left _ _) hjB
  have hjM : M ≤ j :=
    le_trans (le_trans (le_max_left M 1) (le_max_right i₁ (max M 1))) hjB
  have hlt_j : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j) < k :=
    hreg j hj_i₁
  have hall_j : ∀ v ∈ profileAtGlobal nba σ σs dec w u i hstart hrun hprt j, v < k := by
    intro v hv
    by_contra hvk
    exact absurd (kcutLast_ge_of_exists_ge ⟨v, hv, not_lt.mp hvk⟩)
      (Nat.not_le.mpr hlt_j)
  obtain ⟨pos_j, _hidx, hprof_j⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt j
  have hrank_mem : ((((mRun nba σs dec (mInit nba σ) w j).comps i).rank pos_j).val)
      ∈ profileAtGlobal nba σ σs dec w u i hstart hrun hprt j := by
    rw [hprof_j]
    have hl := RankTuple.rankProfile_last
      ((mRun nba σs dec (mInit nba σ) w j).comps i).toRankTuple pos_j
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    rw [hys]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hrank_pos_lt : ((((mRun nba σs dec (mInit nba σ) w j).comps i).rank pos_j).val) < k :=
    hall_j _ hrank_mem
  have hneP : (MComponent.rightChild nba ((mRun nba σs dec (mInit nba σ) w j).comps i) pos_j (w j)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w j) (w j)).comps i).Nonempty :=
    rc_weakened_nonempty_of_rank_lt nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec i
      (kdom j hjM) pos_j hrank_pos_lt
  have h_qj : u j ∈ ((mRun nba σs dec (mInit nba σ) w j).comps i).Qt :=
    (mRun_tracks nba σ σs dec hstart hrun).2 j i (hprt j)
  have h_pos_j : u j ∈ ((mRun nba σs dec (mInit nba σ) w j).comps i).sets pos_j := by
    rw [MComponent.mem_Qt] at h_qj
    obtain ⟨j', hj'⟩ := h_qj
    have h1 := RankTuple.idxOf_eq_some_of_mem
      (c := ((mRun nba σs dec (mInit nba σ) w j).comps i).toRankTuple) hj'
    have h2 : j' = pos_j := Option.some.inj (h1.symm.trans _hidx)
    rwa [h2] at hj'
  have h_img_pos : u (j + 1)
      ∈ nba.setImage (((mRun nba σs dec (mInit nba σ) w j).comps i).sets pos_j) (w j) := by
    rw [LTS.mem_setImage]; exact ⟨u j, h_pos_j, hrun j⟩
  have hp_le : (p : ℕ) ≤ (pos_j : ℕ) := by
    by_contra hnot
    have hp_gt : (pos_j : ℕ) < (p : ℕ) := by omega
    have h_subset : ((mRun nba σs dec (mInit nba σ) w j).comps i).sets pos_j
        ⊆ ((mRun nba σs dec (mInit nba σ) w j).comps i).leftUnion p := by
      intro q hq; exact Set.mem_iUnion.mpr ⟨⟨pos_j, hp_gt⟩, hq⟩
    have h_img_sub : nba.setImage (((mRun nba σs dec (mInit nba σ) w j).comps i).sets pos_j) (w j)
        ⊆ nba.setImage (((mRun nba σs dec (mInit nba σ) w j).comps i).leftUnion p) (w j) := by
      intro q' hq'; rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'; exact ⟨s, h_subset hs, htr⟩
    have hp_red := hj_lc.1
    rw [MComponent.reducedSucc] at hp_red
    exact absurd (h_img_sub h_img_pos) hp_red.2
  have hne_p : (MComponent.leftChild nba ((mRun nba σs dec (mInit nba σ) w j).comps i) p (w j)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w j) (w j)).comps i).Nonempty :=
    ⟨u (j + 1), hj_lc, by rw [Relocate.Wi_eq]; exact fun h => h.2 (hprt (j + 1))⟩
  obtain ⟨h', heq'⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt j
  have hqset : u (j + 1)
      ∈ (finalComp nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i).sets
        (mlpsiF nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i p hne_p) :=
    mlpsiF_subset nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i p hne_p
      ⟨hj_lc, by rw [Relocate.Wi_eq]; exact fun h => h.2 (hprt (j + 1))⟩
  have hprof_j1 : profileAtGlobal nba σ σs dec w u i hstart hrun hprt (j + 1)
      = RankTuple.rankProfile
        (finalComp nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i).toRankTuple
        (mlpsiF nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i p hne_p) :=
    heq'.trans
      (RankTuple.rankProfileOf_eq_of_mem
        (c := (finalComp nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i).toRankTuple)
        (u (j + 1)) h'
        (mlpsiF nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i p hne_p) hqset)
  have htransport : RankTuple.rankProfile
        (finalComp nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i).toRankTuple
        (mhpsiFOr nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i (dlt j) pos_j)
      = profileAtGlobal nba σ σs dec w u i hstart hrun hprt j :=
    (mhpsiFOr_rankProfile_eq nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i
      (hk j hjM) (kdom j hjM) (hdense j hjM) (dlt j) pos_j hrank_pos_lt).trans hprof_j.symm
  have hplt := mRun_left_visit_profileLT nba σ σs dec
    (mRun nba σs dec (mInit nba σ) w j) (w j) i (hk j hjM) (kdom j hjM) (dlt j)
    p pos_j hp_le hrank_pos_lt hne_p
  rw [← hprof_j1, htransport] at hplt
  have heq : profileAtGlobal nba σ σs dec w u i hstart hrun hprt j
      = profileAtGlobal nba σ σs dec w u i hstart hrun hprt (j + 1) :=
    profile_eq_of_profileEqk_of_kcutLast_lt (hstab j hj_i₁) hlt_j
  rw [heq] at hplt
  exact profileLT_irrefl _ hplt

end

end LeanNbadet.Determinize
