/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Lineage
public import LeanNbadet.Determinize.Modular.GlobalProfileMono
public import LeanNbadet.Prelim.Konig

/-!
# Modular accepting-run reconstruction (port of `lem:dpa_to_nba`)

The `r = 0` completeness analysis uses the thesis's good-pieces/ancestor
argument (`Completeness/E2`, `Completeness/E3`) on the modular run's tuples.
`Modular/Lineage.lean` supplies the run-DAG foundation (`mDagPiece`,
`mDagPiece_predecessor`, `mSlot`, `mRankSet`); this module builds the
good-pieces bricks on top.

Thesis references: `det:1849–1913` (`lem:goodpieces`), `det:1454–1532`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState Filter

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}

/-- **A green rank's carrier is non-empty:** at a step where `r` is green in
    tuple `i'`, the rank-`r` merged set `mRankSet` is non-empty (a green rank
    survives the prune and is not red). -/
lemma mRankSet_nonempty_of_green (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) {r : ℕ}
    (hgreen : r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').green) :
    (mRankSet nba σ σs dec w t i' r).Nonempty := by
  apply mRankSet_nonempty_of_not_red nba σ σs dec w t i'
  · -- `r` is a rank of the relocated pre-slice
    have himg : r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t)
        dec i').slice.map (·.r) :=
      (green_iff_in_slice_and_ranksAtEmpty
        ((mReloc nba (mRun nba σs dec (mInit nba σ) w t) (w t)).comps i').toPreSlice
        (dec := dec) r).mp (by
          simpa only [mPruneOf, MComponent.mPrune] using hgreen) |>.1
    have himg' : r ∈ (prune ((mReloc nba (mRun nba σs dec (mInit nba σ) w t)
        (w t)).comps i').toPreSlice (dec := dec)).slice.map (·.r) := by
      simpa only [mPruneOf, MComponent.mPrune] using himg
    have hps : ∃ e ∈ ((mReloc nba (mRun nba σs dec (mInit nba σ) w t)
        (w t)).comps i').toPreSlice, e.r = r := by
      rcases consolidated_rank_tracking
          ((mReloc nba (mRun nba σs dec (mInit nba σ) w t) (w t)).comps i').toPreSlice
          (dec := dec) r himg' with hrae | ⟨e, he, hne, her⟩
      · obtain ⟨e, he, her, -⟩ := exists_empty_of_mem_ranksAtEmpty
          ((mReloc nba (mRun nba σs dec (mInit nba σ) w t) (w t)).comps i').toPreSlice
          (dec := dec) hrae
        exact ⟨e, he, her⟩
      · exact ⟨e, he, her⟩
    obtain ⟨e, he, her⟩ := hps
    exact List.mem_map.mpr ⟨e, he, her⟩
  · -- a green rank is never red
    intro hred
    exact not_mem_green_of_mem_red
      ((mReloc nba (mRun nba σs dec (mInit nba σ) w t) (w t)).comps i').toPreSlice
      (dec := dec)
      (by simpa only [mPruneOf, MComponent.mPrune] using hred)
      (by simpa only [mPruneOf, MComponent.mPrune] using hgreen)



/-- **Run-DAG coverage in the terminal regime** (`S_new = ∅`, `StepRegime`):
    every state of the successor component's set `j'` lies in a run-DAG piece
    from some position of the current component. -/
lemma mem_mDagPiece_of_mem_finalComp_settled [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (t : ℕ) (i' : Fin σ.m) (K : ℕ) (d : StepRegime nba σ σs w i' t K)
    (hSnew : Relocate.Snew σ
      (mStep nba (mRun nba σs (ambientDec Q) (mInit nba σ) w t) (w t)).comps
      (nba.setImage (mRun nba σs (ambientDec Q) (mInit nba σ) w t).buffer (w t)) i' = ∅)
    (j' : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i').arity)
    {q : Q} (hq : q ∈ ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i').sets j') :
    ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      q ∈ mDagPiece nba σ σs (ambientDec Q) w t i' j j' := by
  classical
  let s := mRun nba σs (ambientDec Q) (mInit nba σ) w t
  let stepSlice := (prune (LeanNbadet.Determinize.step nba
    ((s.comps i').toComponent d.hpos d.hne) (w t))).slice
  let σl := ((mPruneOf_slice_settled nba s (w t) (ambientDec Q) i' d.hpos d.hne d.hsub
      hSnew d.hbig) ▸ σs.choose (mPruneOf nba s (w t) (ambientDec Q) i').slice
      (mK nba s (w t) (ambientDec Q)) (mGreen nba s (w t) (ambientDec Q)) d.hlen).unrelabel
    d.hmono d.hκ
  let lm := mergeSlice stepSlice σl
  have hmr : mergedSlices nba s (w t) (ambientDec Q) σs i'
      = lm.map (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i' else r)) :=
    mergedSlices_eq_map_relabel nba s (w t) (ambientDec Q) σs i'
      d.hpos d.hne d.hsub hSnew d.hbig d.hlen d.ks d.hκ d.hmono
  have har : (finalComp nba s (w t) (ambientDec Q) σs i').arity = lm.length := by
    rw [show (finalComp nba s (w t) (ambientDec Q) σs i').arity
        = (mergedSlices nba s (w t) (ambientDec Q) σs i').length from rfl, hmr, List.length_map]
  have hjlm : j'.val < lm.length := har ▸ j'.isLt
  have hmlen : j'.val < (mergedSlices nba s (w t) (ambientDec Q) σs i').length := by
    rw [show (mergedSlices nba s (w t) (ambientDec Q) σs i').length = lm.length from by
      rw [hmr, List.length_map]]
    exact hjlm
  have hq_lm : q ∈ (lm.get ⟨j'.val, hjlm⟩).s := by
    have h1 : q ∈ ((mergedSlices nba s (w t) (ambientDec Q) σs i').get
        ⟨j'.val, hmlen⟩).s := hq
    rw [List.get_eq_getElem] at h1
    rw [getElem_congr_coll hmr] at h1
    rw [List.getElem_map, PreEntry.relabel_s] at h1
    simpa using h1
  obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp (mergeSlice_entry_s_subset σl ⟨j'.val, hjlm⟩ hq_lm)
  obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp
    (prune_slice_entry_s_subset (LeanNbadet.Determinize.step nba
      ((s.comps i').toComponent d.hpos d.hne) (w t)) (dec := ambientDec Q) a
      (by simpa only [stepSlice] using hqa))
  -- the step entry is a left/right child of a current position
  have hk_mem : (LeanNbadet.Determinize.step nba ((s.comps i').toComponent d.hpos d.hne)
      (w t)).get k ∈ LeanNbadet.Determinize.step nba ((s.comps i').toComponent d.hpos d.hne)
      (w t) := List.get_mem _ _
  rcases step_entry_shape nba ((s.comps i').toComponent d.hpos d.hne) (w t) _ hk_mem with
    ⟨m, heq⟩ | ⟨m, heq⟩
  · refine ⟨m, ?_⟩
    have hqred : q ∈ reducedSucc nba ((s.comps i').toComponent d.hpos d.hne) m (w t) := by
      have := hqk
      rw [heq] at this
      exact this.1
    exact ⟨hqred, hq⟩
  · refine ⟨m, ?_⟩
    have hqred : q ∈ reducedSucc nba ((s.comps i').toComponent d.hpos d.hne) m (w t) := by
      have := hqk
      rw [heq] at this
      exact this.1
    exact ⟨hqred, hq⟩

/-- **Predecessor extraction in the settled regime** (`S_new = ∅`, `StepRegime`):
    a state of the successor component's set `j'` has a predecessor in a current
    component set, whose reduced successors (under `w t`) reach it.  Modular
    analogue of the base `pred_of_mem_nextComp`. -/
lemma pred_of_mem_finalComp_settled [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (t : ℕ) (i' : Fin σ.m) (K : ℕ) (d : StepRegime nba σ σs w i' t K)
    (hSnew : Relocate.Snew σ
      (mStep nba (mRun nba σs (ambientDec Q) (mInit nba σ) w t) (w t)).comps
      (nba.setImage (mRun nba σs (ambientDec Q) (mInit nba σ) w t).buffer (w t)) i' = ∅)
    (j' : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i').arity)
    {q : Q} (hq : q ∈ ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i').sets j') :
    ∃ (j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity) (p : Q),
      p ∈ ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').sets j
      ∧ nba.Tr p (w t) q
      ∧ q ∈ ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').reducedSucc nba j (w t) := by
  obtain ⟨j, hj⟩ := mem_mDagPiece_of_mem_finalComp_settled nba σ σs w t i' K d hSnew j' hq
  obtain ⟨p, hp, htr⟩ := mDagPiece_predecessor nba σ σs (ambientDec Q) w t i' j j' hj
  exact ⟨j, p, hp, htr, hj.1⟩

/-! ## The modular good set (`good(i)` analogue) -/

/-- The position of a given rank in the current component (modular `rankIdx`). -/
noncomputable def mRankIdx [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (k : ℕ)
    (hk : ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').rank j).val = k) :
    Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity :=
  Classical.choose hk

lemma mRankIdx_spec [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (k : ℕ)
    (hk : ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').rank j).val = k) :
    (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').rank
      (mRankIdx nba σ σs w t i' k hk)).val = k :=
  Classical.choose_spec hk

/-- An infinite unmarked modular run-DAG path starting at position `j` of time
    `t` (modular `BadFrom`). -/
def mBadFrom [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (j : ℕ) : Prop :=
  ∃ (p : ℕ → ℕ)
    (hp : ∀ s, p s < ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + s)).comps i').arity),
    p 0 = j
    ∧ (∀ s, mDagEdge nba σ σs (ambientDec Q) w (t + s) i'
        ⟨p s, hp s⟩ ⟨p (s + 1), hp (s + 1)⟩)
    ∧ (∀ s, ¬ mDagMarked nba σ σs (ambientDec Q) w (t + s) i'
        ⟨p s, hp s⟩ ⟨p (s + 1), hp (s + 1)⟩)

/-- The candidate set for the bad left neighbour below the rank-`k` position. -/
noncomputable def mGoodLeftCand [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (k : ℕ)
    (hk : ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').rank j).val = k) : Finset ℕ :=
  (Finset.range ((mRankIdx nba σ σs w t i' k hk : Fin _) : ℕ)).filter
    (fun j => mBadFrom nba σ σs w t i' j)

/-- The maximal bad-path starting index below the rank-`k` position. -/
noncomputable def mGoodLeft [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (k : ℕ)
    (hk : ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').rank j).val = k) : Option ℕ :=
  if h : (mGoodLeftCand nba σ σs w t i' k hk).Nonempty then
    some ((mGoodLeftCand nba σ σs w t i' k hk).max' h)
  else none

lemma mGoodLeft_spec [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (k : ℕ)
    (hk : ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').rank j).val = k) {l : ℕ}
    (hl : mGoodLeft nba σ σs w t i' k hk = some l) :
    (mGoodLeftCand nba σ σs w t i' k hk).Nonempty
    ∧ l ∈ mGoodLeftCand nba σ σs w t i' k hk
    ∧ ∀ j ∈ mGoodLeftCand nba σ σs w t i' k hk, j ≤ l := by
  unfold mGoodLeft at hl
  split at hl
  · rename_i h
    rw [Option.some.injEq] at hl
    subst hl
    exact ⟨h, Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
  · exact absurd hl (by simp)

lemma mGoodLeft_lt [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (k : ℕ)
    (hk : ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').rank j).val = k) {l : ℕ}
    (hl : mGoodLeft nba σ σs w t i' k hk = some l) :
    l < (mRankIdx nba σ σs w t i' k hk : Fin _) := by
  have hmem := (mGoodLeft_spec nba σ σs w t i' k hk hl).2.1
  rw [mGoodLeftCand, Finset.mem_filter, Finset.mem_range] at hmem
  exact hmem.1

/-- `mGoodSet`: the union of the component's sets from just right of the bad
    left neighbour up to the rank-`k` position (modular `goodSet`). -/
def mGoodSet [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (k : ℕ)
    (hk : ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').rank j).val = k) : Set Q :=
  {q | ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      (∀ l, mGoodLeft nba σ σs w t i' k hk = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (mRankIdx nba σ σs w t i' k hk : Fin _)
      ∧ q ∈ ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').sets j}

/-- `mGoodSet` is non-empty (it contains the rank-`k` set). -/
lemma mGoodSet_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (k : ℕ)
    (hk : ∃ j : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').rank j).val = k)
    (hne : ∀ j, (((mRun nba σs (ambientDec Q) (mInit nba σ) w t).comps i').sets j).Nonempty) :
    (mGoodSet nba σ σs w t i' k hk).Nonempty := by
  obtain ⟨q, hq⟩ := hne (mRankIdx nba σ σs w t i' k hk)
  exact ⟨q, mRankIdx nba σ σs w t i' k hk, fun l hl => mGoodLeft_lt nba σ σs w t i' k hk hl,
    le_rfl, hq⟩

/-- The fresh rank `stepPool + i` of the relocated `S_new` entry is strictly
    above every stepped rank (needed for `mem_pruneR_snoc_empty`). -/
lemma mStep_toPreSlice_rank_lt_fresh (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) :
    ∀ e ∈ ((mStep nba s x).comps i).toPreSlice, e.r < (mStep nba s x).poolSize + i := by
  intro e he
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  rw [← hje, toPreSlice_getElem]
  have h := mStep_rank_lt_stepPool nba s x i
    (⟨j, by simpa [MComponent.toPreSlice_length] using hj⟩ : Fin ((mStep nba s x).comps i).arity)
  change (((mStep nba s x).comps i).rank _).val < (mStep nba s x).poolSize + i
  have hpool : (mStep nba s x).poolSize = s.stepPool := rfl
  omega

/-- **Rank `0` is not red in the settled regime** (`Wᵢ` avoided, `S_new = ∅`):
    the relocated prune is the prune of the stepped list plus a trailing empty
    entry at rank `stepPool + i`, and rank `0` is never red in the stepped list
    (`mComponent_step_zero_not_red`, whose `hΔ` holds because the leftmost set is
    non-empty and the NBA is total).  No `hsettled`/`hΔ` hypothesis on the
    relocate filtering is needed here. -/
lemma mPruneOf_zero_not_red_of_settled [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (harS : 0 < (s.comps i).arity)
    (hne0 : ((s.comps i).sets ⟨0, harS⟩).Nonempty)
    (hpool : s.poolSize + s.offset i ≠ 0)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅) :
    0 ∉ (mPruneOf nba s x dec i).red := by
  classical
  have hbound : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have := s.offset_add_arity_le_total i
    have h3 : s.stepPool = s.poolSize + s.totalArity := rfl
    omega
  have hΔ : ((s.comps i).reducedSucc nba ⟨0, harS⟩ x).Nonempty :=
    MComponent.reducedSucc_zero_nonempty nba (s.comps i) harS x hne0 htotal
  have hstep : 0 ∉ (prune ((mStep nba s x).comps i).toPreSlice (dec := dec)).red :=
    mComponent_step_zero_not_red nba (s.comps i) x (s.offset i) s.stepPool
      hbound harS hΔ hpool
  have hlist : ((mReloc nba s x).comps i).toPreSlice
      = ((mStep nba s x).comps i).toPreSlice ++ [⟨∅, s.stepPool + i⟩] := by
    rw [mReloc_toPreSlice, map_sdiff_eq_self hsub, hSnew]
    simp only [MacroState.mStep]
  rw [mPruneOf, MComponent.mPrune, hlist]
  rw [mem_pruneR_snoc_empty ((mStep nba s x).comps i).toPreSlice (s.stepPool + i)
    (by
      intro e he
      have := mStep_toPreSlice_rank_lt_fresh nba σ s x i e he
      simpa only [MacroState.mStep] using this) 0]
  rintro (h | h)
  · exact hstep h
  · omega

/-- **The modular run's pool is positive when a component is non-empty**
    (no run hypothesis needed): the pool is the total merged length. -/
lemma mState_poolSize_pos_of_arity [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    {n : ℕ} (hn : 0 < n) (har : 0 < ((mState nba σ σs w n).comps i).arity) :
    0 < (mState nba σ σs w n).poolSize := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlen : 0 < (mergedSlices nba (mState nba σ σs w m) (w m) (ambientDec Q) σs i).length := by
    simpa [mState, mRun_succ, mTransition, finalComp] using har
  have hsum : (mState nba σ σs w (m + 1)).poolSize
      = ∑ j : Fin σ.m, (mergedSlices nba (mState nba σ σs w m) (w m)
          (ambientDec Q) σs j).length := by
    change (mTransition nba (mState nba σ σs w m) (w m) (ambientDec Q) σs).poolSize = _
    rw [show (mTransition nba (mState nba σ σs w m) (w m) (ambientDec Q) σs).poolSize
        = (allRanks nba (mState nba σ σs w m) (w m) (ambientDec Q) σs).length from rfl,
      allRanks, List.length_flatten, List.map_ofFn]
    simp only [List.sum_ofFn, Function.comp_apply, List.length_map]
  rw [hsum]
  exact lt_of_lt_of_le hlen
    (Finset.single_le_sum
      (f := fun j : Fin σ.m => (mergedSlices nba (mState nba σ σs w m) (w m)
        (ambientDec Q) σs j).length) (fun j _ => Nat.zero_le _) (Finset.mem_univ i))


/-- **Rank `0` not red in the settled regime for an empty tuple.**  If the
    current component is empty (`arity = 0`), the relocated prune consists of
    the single fresh `S_new` entry with rank `stepPool + i`; this rank is
    positive whenever the step pool is, so rank `0` is not red. -/
lemma mPruneOf_zero_not_red_of_settled_arity_zero [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (har : (s.comps i).arity = 0)
    (hstepPool : 0 < (mStep nba s x).poolSize)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅) :
    0 ∉ (mPruneOf nba s x dec i).red := by
  classical
  have hlist : ((mReloc nba s x).comps i).toPreSlice
      = ((mStep nba s x).comps i).toPreSlice ++ [⟨∅, s.stepPool + i⟩] := by
    rw [mReloc_toPreSlice, map_sdiff_eq_self hsub, hSnew]
    simp only [MacroState.mStep]
  have hempty : ((mStep nba s x).comps i).toPreSlice = [] := by
    apply List.length_eq_zero_iff.mp
    rw [MComponent.toPreSlice_length]
    simp only [MacroState.mStep, MComponent.step]
    omega
  rw [mPruneOf, MComponent.mPrune, hlist, hempty]
  rw [mem_pruneR_snoc_empty ([] : PreSlice Q) (s.stepPool + i)
    (by intro e he; simp at he) 0]
  rintro (h | h)
  · simp [prune, pruneWalk] at h
  · have hr : s.stepPool + i ≠ 0 := by
      have hp : (mStep nba s x).poolSize = s.stepPool := rfl
      omega
    exact hr h.symm

/-- **Eventual rank-`0` non-redness from eventual settlement.**  If tuple `i` is
    eventually in the settled regime (`Wᵢ` avoided, `S_new = ∅`) and the step
    pool is eventually positive, then rank `0` is eventually not red in `i`'s
    prune.  No NBA run and no eventual non-emptiness are required: an empty
    tuple is handled by `mPruneOf_zero_not_red_of_settled_arity_zero`. -/
lemma eventually_zero_not_red_of_eventually_settled [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hstepPool : ∀ᶠ t in atTop, 0 < (mStep nba (mState nba σ σs w t) (w t)).poolSize)
    (hsub : ∀ᶠ t in atTop, ∀ e ∈ ((mStep nba (mState nba σ σs w t) (w t)).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba (mState nba σ σs w t) (w t)).comps i)ᶜ)
    (hSnew : ∀ᶠ t in atTop,
      Relocate.Snew σ (mStep nba (mState nba σ σs w t) (w t)).comps
        (nba.setImage (mState nba σ σs w t).buffer (w t)) i = ∅) :
    ∀ᶠ t in atTop,
      0 ∉ (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).red := by
  have hge1 : ∀ᶠ t in atTop, 1 ≤ t := Filter.eventually_atTop.mpr ⟨1, fun t ht => ht⟩
  refine (hsub.and (hSnew.and (hstepPool.and hge1))).mono ?_
  rintro t ⟨hsub_t, hSnew_t, hsp_t, ht1⟩
  have hn : 0 < t := lt_of_lt_of_le Nat.zero_lt_one ht1
  by_cases har : 0 < ((mState nba σ σs w t).comps i).arity
  · have hpool : (mState nba σ σs w t).poolSize + (mState nba σ σs w t).offset i ≠ 0 := by
      have hp := mState_poolSize_pos_of_arity nba σ σs w i hn har
      omega
    exact mPruneOf_zero_not_red_of_settled nba σ (mState nba σ σs w t) (w t)
      (ambientDec Q) i har
      (mState_comps_sets_nonempty nba σ σs w i t hn ⟨0, har⟩)
      hpool htotal hsub_t hSnew_t
  · have h0 : ((mState nba σ σs w t).comps i).arity = 0 := Nat.eq_zero_of_not_pos har
    exact mPruneOf_zero_not_red_of_settled_arity_zero nba σ (mState nba σ σs w t) (w t)
      (ambientDec Q) i h0 hsp_t hsub_t hSnew_t

end LeanNbadet.Determinize
