/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.Dpa

/-!
# The lineage framework (M5 Layer 3)

The general-`m` completeness analysis needs to know how a tuple's tracked set
`Qt_i` evolves along the modular run, and that in the terminal tuple the
rank-`0` set's lineage is carried.  This module develops that infrastructure:

* `finalComp_Qt_eq` — the exact advance identity
  `Qt_i(n+1) = (setImage(Qt_i(n)) ∪ Wall) ∩ prt i`.

Thesis references: `opt:NNN` = `optimizations.tex`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

variable {Q Symbol : Type*}

/-- **The tracked-set advance identity:** the successor tuple's tracked set is
    the successor image of the current tracked set, unioned with the wrongly
    placed states `Wall`, restricted to the responsibility `prt i`. -/
lemma finalComp_Qt_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).Qt =
      (nba.setImage ((s.comps i).Qt) x
        ∪ Relocate.Wall σ (mStep nba s x).comps (mStep nba s x).buffer) ∩ σ.prt i := by
  have h1 : (finalComp nba s x dec σs i).Qt = ((mReloc nba s x).comps i).Qt :=
    Set.Subset.antisymm (finalComp_Qt_subset nba s x dec σs i)
      (mReloc_Qt_subset_finalComp nba s x dec σs i)
  rw [h1]
  simp only [mReloc, relocate]
  rw [StepState.relocatedComp_Qt]
  congr 1
  congr 1
  simp only [mStep]
  exact MComponent.step_Qt nba (s.comps i) x (s.offset i) s.stepPool _

/-- The successor tracked set is contained in the successor image unioned with
    the wrongly-placed states. -/
lemma finalComp_Qt_subset_union (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).Qt ⊆
      nba.setImage ((s.comps i).Qt) x
        ∪ Relocate.Wall σ (mStep nba s x).comps (mStep nba s x).buffer :=
  (finalComp_Qt_eq nba σ s x dec σs i).le.trans Set.inter_subset_left

/-- Successors of the current tracked set that stay in the responsibility are
    tracked by the successor tuple. -/
lemma image_inter_prt_subset_finalComp_Qt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    nba.setImage ((s.comps i).Qt) x ∩ σ.prt i ⊆ (finalComp nba s x dec σs i).Qt := by
  rw [finalComp_Qt_eq nba σ s x dec σs i]
  exact Set.subset_inter (fun _ h => Or.inl h.1) (fun _ h => h.2)

/-- **Run advance:** a run state tracked by tuple `i` whose successor stays in
    `prt i` is tracked by tuple `i` at the next step. -/
lemma mRun_succ_mem_Qt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m) (u : ℕ → Q)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hu : u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt)
    (hu' : u (n + 1) ∈ σ.prt i) :
    u (n + 1) ∈ ((mRun nba σs dec (mInit nba σ) w (n + 1)).comps i).Qt := by
  rw [MacroState.mRun_succ]
  refine image_inter_prt_subset_finalComp_Qt nba σ
    (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i ⟨?_, hu'⟩
  rw [LTS.mem_setImage]
  exact ⟨u n, hu, hrun n⟩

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

end LeanNbadet.Determinize
