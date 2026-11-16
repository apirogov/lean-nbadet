/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Plugin
public import LeanNbadet.Determinize.Modular.Scc

/-!
# Sanity checks for the modular plugin instances

These lemmas record the local mechanics of the deterministic-SCC and
accepting-SCC rules.  They are the plugin-level counterpart of the base
`step`/relocation sanity checks.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The deterministic rule keeps the arity. -/
@[simp] lemma deterministicComponentRule_step_arity (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
      off poolSize' h).arity) = c.arity := rfl

/-- The deterministic rule uses reduced successors as its sets. -/
@[simp] lemma deterministicComponentRule_step_sets (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (i : Fin c.arity) :
    ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
        off poolSize' h).sets i = c.reducedSucc nba i x := rfl

/-- The deterministic rule inherits the rank value. -/
@[simp] lemma deterministicComponentRule_step_rank (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (i : Fin c.arity) :
    (((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
        off poolSize' h).rank i).val = (c.rank i).val := rfl

/-- The breakpoint rule keeps the standard step. -/
@[simp] lemma breakpointComponentRule_step (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (breakpointComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off poolSize' h
      = MComponent.step nba c x off poolSize' h := rfl

/-- The rejecting store keeps its carrier unchanged. -/
@[simp] lemma rejectingStoreRule_absorb (st W : Set Q) :
    (rejectingStoreRule (Q := Q) (Symbol := Symbol)).absorb st W = st ∪ W := rfl


lemma breakpointRelocateStore_snd_of_empty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2 = (∅, store) := by
  simp [breakpointRelocateStore, hQt]

lemma breakpointRelocateStore_snd_of_nonempty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt ≠ ∅) :
    (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2 = (incoming, ∅) := by
  simp [breakpointRelocateStore, hQt]


/-- An SCC is rejecting when it contains no accepting state. -/
def RejectingSCC (nba : NA.Buchi Q Symbol) (c : NbaSCC nba) : Prop :=
  ∀ q : Q, (q : NbaSCC nba) = c → q ∉ nba.accept

/-- The states belonging to rejecting SCCs. -/
def rejectingStates (nba : NA.Buchi Q Symbol) : Set Q :=
  {q : Q | RejectingSCC nba (q : NbaSCC nba)}

/-- Coverage of the non-rejecting SCCs (the thesis's `Q \ R` condition). -/
def CoversNonRejecting (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) : Prop :=
  ∀ c : NbaSCC nba, ¬ RejectingSCC nba c → ∃ i : Fin σ.m,
    ∀ q : Q, (q : NbaSCC nba) = c → q ∈ σ.prt i

lemma sccPreserving_coversNonRejecting (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (h : SCCPreserving nba σ) :
    CoversNonRejecting nba σ := by
  intro c _hc
  exact h c


/-- The setup that assigns one tuple to every non-rejecting SCC and leaves
    rejecting SCCs unmanaged (to be handled by the rejecting store). -/
noncomputable def activeSCCSetup [Fintype Q] (nba : NA.Buchi Q Symbol) :
    ModularSetup Q := by
  classical
  exact
    { m := Fintype.card {c : NbaSCC nba // ¬ RejectingSCC nba c}
      prt i :=
        {q : Q | ∃ h : ¬ RejectingSCC nba (q : NbaSCC nba),
          (Fintype.equivFin {c : NbaSCC nba // ¬ RejectingSCC nba c})
            ⟨(q : NbaSCC nba), h⟩ = i}
      prt_disjoint := by
        intro i j hij
        rw [Set.disjoint_left]
        intro q hqi hqj
        rcases hqi with ⟨hi, hieq⟩
        rcases hqj with ⟨hj, hjeq⟩
        exact hij (hieq.symm.trans hjeq) }

lemma activeSCCSetup_covers [Fintype Q] (nba : NA.Buchi Q Symbol) :
    CoversNonRejecting nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba) := by
  classical
  intro c hc
  let s : {c : NbaSCC nba // ¬ RejectingSCC nba c} := ⟨c, hc⟩
  refine ⟨(Fintype.equivFin {c : NbaSCC nba // ¬ RejectingSCC nba c}) s, ?_⟩
  intro q hq
  refine ⟨?_, ?_⟩
  · simpa [hq] using hc
  · apply congrArg (Fintype.equivFin {c : NbaSCC nba // ¬ RejectingSCC nba c})
    apply Subtype.ext
    exact hq

end LeanNbadet.Determinize
