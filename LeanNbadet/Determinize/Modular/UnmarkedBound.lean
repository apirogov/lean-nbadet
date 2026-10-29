/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.GoodPred
public import LeanNbadet.Prelim.Konig

/-! # The uniform unmarked bound (König) for the modular run-DAG -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- Run state at (absolute) level `n` for a generic `dec`. -/
noncomputable abbrev mS [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (n : ℕ) : MacroState Q σ :=
  mRun nba σs dec (mInit nba σ) w n

/-- Modular run-DAG prefix reachability, indexed by **absolute level** `L` (so
`step` uses the definitional successor `L+1`, matching `finalComp`). -/
inductive MReach [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (L0 j₀ : ℕ) (i : Fin σ.m)
    (P : (L : ℕ) → Fin ((mS nba σ σs dec w L).comps i).arity → Prop) :
    ℕ → ℕ → Prop
  | zero (hb : j₀ < ((mS nba σ σs dec w L0).comps i).arity) (hr : P L0 ⟨j₀, hb⟩) :
      MReach nba σ σs dec w L0 j₀ i P L0 j₀
  | step {L j j'} (h : MReach nba σ σs dec w L0 j₀ i P L j)
      (hb : j < ((mS nba σ σs dec w L).comps i).arity) (hr : P L ⟨j, hb⟩)
      (hb' : j' < ((mS nba σ σs dec w (L + 1)).comps i).arity)
      (hr' : P (L + 1) ⟨j', hb'⟩)
      (hedge : mDagEdgeXN nba σ σs dec (mS nba σ σs dec w L) (w L) i j hb i j' hb')
      (hnm : ¬ mDagMarkedXN nba σ σs dec (mS nba σ σs dec w L) (w L) i j hb i j' hb') :
      MReach nba σ σs dec w L0 j₀ i P (L + 1) j'

abbrev mUReach [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (L0 j₀ : ℕ) (i : Fin σ.m) : ℕ → ℕ → Prop :=
  MReach nba σ σs dec w L0 j₀ i (fun _ _ => True)

lemma mUReach.level_ge [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {L0 j₀ L j : ℕ} {i : Fin σ.m}
    (h : mUReach nba σ σs dec w L0 j₀ i L j) : L0 ≤ L := by
  induction h with
  | zero => exact le_rfl
  | step _ _ _ _ _ _ _ ih => exact le_trans ih (Nat.le_succ _)

lemma mUReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {L0 j₀ L j : ℕ} {i : Fin σ.m}
    (h : mUReach nba σ σs dec w L0 j₀ i L j) :
    j < ((mS nba σ σs dec w L).comps i).arity := by
  induction h with
  | zero hb _ => exact hb
  | step _ _ _ hb' _ _ _ => exact hb'

lemma mUReach.start [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {L0 j₀ L j : ℕ} {i : Fin σ.m}
    (h : mUReach nba σ σs dec w L0 j₀ i L j) (hL : L = L0) : j = j₀ := by
  subst hL
  cases h with
  | zero => rfl
  | step h _ _ _ _ _ _ =>
    have := mUReach.level_ge nba σ σs dec w h
    omega

/-- A modular unmarked edge from level `L` to `L+1`. -/
def mBadRel [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (L : ℕ) (i : Fin σ.m) (j j' : ℕ) : Prop :=
  ∃ (hb : j < ((mS nba σ σs dec w L).comps i).arity)
    (hb' : j' < ((mS nba σ σs dec w (L + 1)).comps i).arity),
    mDagEdgeXN nba σ σs dec (mS nba σ σs dec w L) (w L) i j hb i j' hb'
    ∧ ¬ mDagMarkedXN nba σ σs dec (mS nba σ σs dec w L) (w L) i j hb i j' hb'

end LeanNbadet.Determinize
