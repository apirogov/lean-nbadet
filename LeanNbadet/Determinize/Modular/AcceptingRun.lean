/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Lineage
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

open MacroState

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

end LeanNbadet.Determinize
