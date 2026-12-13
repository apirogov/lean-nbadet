/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFinal
public import LeanNbadet.Determinize.Modular.PluginFamily

/-!
# Store-rule facts

Basic facts shared by the empty, background, and rejecting store rules.  These
are the first layer of the store-parametric interface used to unify the base,
modular, and heuristic constructions.  See `UNIFY.md`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- A store rule whose `init` keeps the unmanaged start set tracks exactly the
    NBA start states. -/
lemma initFam_tracked_of_init {σ : ModularSetup Q} (st : StoreRule Q Symbol)
    (nba : NA.Buchi Q Symbol)
    (hinit : st.init (nba.start \ ⋃ i, σ.prt i) = nba.start \ ⋃ i, σ.prt i) :
    (RawState.initFam st nba σ).Tracked = nba.start := by
  ext q
  rw [RawState.mem_tracked]
  constructor
  · rintro (hstore | ⟨i, hi⟩)
    · simp only [RawState.initFam] at hstore
      rw [hinit] at hstore
      exact hstore.1
    · have hqi : q ∈ nba.start ∩ σ.prt i := by
        simpa [RawState.initFam, MComponent.Qt] using hi
      exact hqi.1
  · intro hq
    by_cases hU : ∃ i : Fin σ.m, q ∈ σ.prt i
    · right
      refine ⟨hU.choose, ?_⟩
      exact Set.mem_iUnion.mpr ⟨⟨0, by simp [RawState.initFam]⟩, hq, hU.choose_spec⟩
    · left
      change q ∈ st.init (nba.start \ ⋃ i, σ.prt i)
      rw [hinit]
      exact ⟨hq, by simpa only [Set.mem_iUnion] using hU⟩

/-- The background store keeps the unmanaged start set. -/
lemma backgroundStoreRule_init_unmanaged {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) :
    (backgroundStoreRule (Q := Q) (Symbol := Symbol) (Set.univ : Set Q)).init
        (nba.start \ ⋃ i, σ.prt i) = nba.start \ ⋃ i, σ.prt i := by
  simp only [backgroundStoreRule, Set.inter_univ]

/-- The rejecting store keeps the unmanaged start set. -/
lemma rejectingStoreRule_init_unmanaged {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) :
    (rejectingStoreRule (Q := Q) (Symbol := Symbol)).init
        (nba.start \ ⋃ i, σ.prt i) = nba.start \ ⋃ i, σ.prt i := rfl

/-- The empty store keeps the unmanaged start set exactly when every state is
    managed. -/
lemma emptyStoreRule_init_unmanaged {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (hU : ⋃ i, σ.prt i = (Set.univ : Set Q)) :
    (emptyStoreRule (Q := Q) (Symbol := Symbol)).init
        (nba.start \ ⋃ i, σ.prt i) = nba.start \ ⋃ i, σ.prt i := by
  rw [hU, Set.sdiff_univ]
  rfl

/-- Initial tracking for the background store. -/
lemma initFam_tracked_background {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) :
    (RawState.initFam
      (backgroundStoreRule (Q := Q) (Symbol := Symbol) (Set.univ : Set Q)) nba σ).Tracked
      = nba.start :=
  initFam_tracked_of_init _ nba (backgroundStoreRule_init_unmanaged nba)

/-- Initial tracking for the rejecting store. -/
lemma initFam_tracked_rejecting {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) :
    (RawState.initFam rejectingStoreRule nba σ).Tracked = nba.start :=
  initFam_tracked_of_init _ nba (rejectingStoreRule_init_unmanaged nba)

/-- Initial tracking for the empty store under full coverage. -/
lemma initFam_tracked_empty {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (hU : ⋃ i, σ.prt i = (Set.univ : Set Q)) :
    (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ).Tracked = nba.start :=
  initFam_tracked_of_init _ nba (emptyStoreRule_init_unmanaged nba hU)

/-- The rejecting store's step is the successor image. -/
lemma rejectingStoreRule_step_eq_image {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) :
    s.stepStoreOf rejectingStoreRule nba x = nba.setImage s.store x := rfl

/-- The rejecting store's carrier is the store itself. -/
lemma rejectingStoreRule_carrier_eq {σ : ModularSetup Q}
    (s : RawState Q σ) :
    (rejectingStoreRule (Q := Q) (Symbol := Symbol)).carrier s.store = s.store := rfl

/-- The background store's step is the successor image. -/
lemma backgroundStoreRule_step_eq_image {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) :
    s.stepStoreOf (backgroundStoreRule (Q := Q) (Symbol := Symbol) (Set.univ : Set Q)) nba x
      = nba.setImage s.store x := by
  rw [RawState.stepStoreOf]
  simp only [backgroundStoreRule, Set.inter_univ]

end LeanNbadet.Determinize
