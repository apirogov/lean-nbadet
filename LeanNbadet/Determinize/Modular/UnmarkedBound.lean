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

/-- Modular run-DAG prefix reachability, indexed by level *offset* `s` from
`t0` (so `step` uses `t0+(s+1)`, definitionally `(t0+s)+1`). -/
inductive MReach [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t0 j₀ : ℕ) (i : Fin σ.m)
    (P : (s : ℕ) → Fin ((mS nba σ σs dec w (t0 + s)).comps i).arity → Prop) :
    ℕ → ℕ → Prop
  | zero (hb : j₀ < ((mS nba σ σs dec w (t0 + 0)).comps i).arity) (hr : P 0 ⟨j₀, hb⟩) :
      MReach nba σ σs dec w t0 j₀ i P 0 j₀
  | step {s j j'} (h : MReach nba σ σs dec w t0 j₀ i P s j)
      (hb : j < ((mS nba σ σs dec w (t0 + s)).comps i).arity) (hr : P s ⟨j, hb⟩)
      (hb' : j' < ((mS nba σ σs dec w (t0 + (s + 1))).comps i).arity)
      (hr' : P (s + 1) ⟨j', hb'⟩)
      (hedge : mDagEdgeXN nba σ σs dec (mS nba σ σs dec w (t0 + s)) (w (t0 + s))
        i j hb i j' hb')
      (hnm : ¬ mDagMarkedXN nba σ σs dec (mS nba σ σs dec w (t0 + s)) (w (t0 + s))
        i j hb i j' hb') :
      MReach nba σ σs dec w t0 j₀ i P (s + 1) j'

abbrev mUReach [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t0 j₀ : ℕ) (i : Fin σ.m) : ℕ → ℕ → Prop :=
  MReach nba σ σs dec w t0 j₀ i (fun _ _ => True)

lemma mUReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin σ.m}
    (h : mUReach nba σ σs dec w t0 j₀ i s j) :
    j < ((mS nba σ σs dec w (t0 + s)).comps i).arity := by
  induction h with
  | zero hb _ => exact hb
  | step _ _ _ hb' _ _ _ => exact hb'

lemma mUReach.start [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin σ.m}
    (h : mUReach nba σ σs dec w t0 j₀ i s j) (h0 : s = 0) : j = j₀ := by
  subst h0; cases h with | zero => rfl

/-- A modular unmarked edge from level `L` to `L+1`. -/
def mBadRel [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t0 s : ℕ) (i : Fin σ.m) (j j' : ℕ) : Prop :=
  ∃ (hb : j < ((mS nba σ σs dec w (t0 + s)).comps i).arity)
    (hb' : j' < ((mS nba σ σs dec w (t0 + (s + 1))).comps i).arity),
    mDagEdgeXN nba σ σs dec (mS nba σ σs dec w (t0 + s)) (w (t0 + s)) i j hb i j' hb'
    ∧ ¬ mDagMarkedXN nba σ σs dec (mS nba σ σs dec w (t0 + s)) (w (t0 + s))
        i j hb i j' hb'

end LeanNbadet.Determinize
