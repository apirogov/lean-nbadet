/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ProfileMono.Core

/-!
# Child-slot geometry of the component rules

The standard and accepting-breakpoint component rules split each source
position into two child slots: the left (accepting) slot carries a fresh rank,
the right (non-accepting) slot inherits the source rank.  The deterministic
rule keeps one child slot per position and inherits the rank.

`ChildSlotSpec` records this shape generically, so the child-slot membership
and the relocated-slot position are proved once.  The three rule instances
supply only the arithmetic of their flat slot indices.

The relocated pre-slice is the stepped pre-slice with the wrong states removed,
followed by at most one fresh incoming entry (`S_new`, possibly joined with the
released store states).  `heuristicChildSlotOfSpec` therefore only needs the
prefix equation of the rule's relocation, not its whole geometry.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The child-slot geometry of a component rule.

Each source position `j` has `branchCount` child slots at the flat step
positions `slotOf j b`.  Every reduced successor lies in one of them, and the
carried rank is either the source rank or the fresh rank of the position. -/
structure ChildSlotSpec (rule : ComponentRule Q Symbol) where
  /-- The number of child slots per source position. -/
  branchCount : ℕ
  /-- The flat step position of the child in branch `b` of source position `j`. -/
  slotOf : ℕ → Fin branchCount → ℕ
  /-- Every reduced successor lies in the child slot of some branch. -/
  slot_mem : ∀ {poolSize : ℕ} (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (j : Fin c.arity) {q : Q}, q ∈ c.reducedSucc nba j x →
      ∃ (b : Fin branchCount) (s : Fin (rule.step nba c x off poolSize' h).arity),
        (s : ℕ) = slotOf (j : ℕ) b ∧
          q ∈ (rule.step nba c x off poolSize' h).sets s
  /-- The child slot inherits the source rank or carries a fresh rank. -/
  slot_rank : ∀ {poolSize : ℕ} (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (j : Fin c.arity) (b : Fin branchCount)
    (s : Fin (rule.step nba c x off poolSize' h).arity), (s : ℕ) = slotOf (j : ℕ) b →
      ((rule.step nba c x off poolSize' h).rank s).val = (c.rank j).val ∨
        ((rule.step nba c x off poolSize' h).rank s).val = poolSize + off + (j : ℕ)

/-- The two child slots of the standard rule: the left (accepting) slot at
`2 * j` and the right (non-accepting) slot at `2 * j + 1`. -/
def splitSlotOf (j : ℕ) (b : Fin 2) : ℕ := 2 * j + (b : ℕ)

@[simp] lemma splitSlotOf_zero (j : ℕ) : splitSlotOf j 0 = 2 * j := by
  simp [splitSlotOf]

@[simp] lemma splitSlotOf_one (j : ℕ) : splitSlotOf j 1 = 2 * j + 1 := by
  simp [splitSlotOf]

/-- The left child at flat position `2 * j` is the left (accepting) child. -/
lemma stepSplit_two_mul {poolSize : ℕ} (c : MComponent Q poolSize) (j : Fin c.arity) :
    c.stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩ = (j, 0) := by
  apply finProdFinEquiv.injective
  change finProdFinEquiv (finProdFinEquiv.symm
      (⟨2 * (j : ℕ), by have := j.isLt; omega⟩ : Fin (c.arity * 2))) = _
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp [finProdFinEquiv]

/-- The right child at flat position `2 * j + 1` is the right (non-accepting)
child. -/
lemma stepSplit_two_mul_add_one {poolSize : ℕ} (c : MComponent Q poolSize)
    (j : Fin c.arity) :
    c.stepSplit ⟨2 * (j : ℕ) + 1, by have := j.isLt; omega⟩ = (j, 1) := by
  apply finProdFinEquiv.injective
  change finProdFinEquiv (finProdFinEquiv.symm
      (⟨2 * (j : ℕ) + 1, by have := j.isLt; omega⟩ : Fin (c.arity * 2))) = _
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp [finProdFinEquiv]
  omega

/-- Child-slot shape of a rule whose step is the standard left/right split. -/
lemma stepChildSlotMem (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (j : Fin c.arity) {q : Q}
    (hq : q ∈ c.reducedSucc nba j x) :
    ∃ (b : Fin 2) (s : Fin (MComponent.step (poolSize := poolSize) nba c x off
        poolSize' h).arity),
      (s : ℕ) = splitSlotOf (j : ℕ) b ∧
        q ∈ (MComponent.step (poolSize := poolSize) nba c x off poolSize' h).sets s := by
  classical
  by_cases hacc : q ∈ nba.accept
  · refine ⟨0, ⟨2 * (j : ℕ), by
        change 2 * (j : ℕ) < c.arity * 2
        have := j.isLt
        omega⟩, by simp [splitSlotOf], ?_⟩
    change q ∈ c.stepSet nba x ⟨2 * (j : ℕ),
      by have := j.isLt; omega⟩
    unfold MComponent.stepSet
    rw [c.stepSplit_two_mul]
    exact ⟨hq, hacc⟩
  · refine ⟨1, ⟨2 * (j : ℕ) + 1, by
        change 2 * (j : ℕ) + 1 < c.arity * 2
        have := j.isLt
        omega⟩, by simp [splitSlotOf], ?_⟩
    change q ∈ c.stepSet nba x ⟨2 * (j : ℕ) + 1,
      by have := j.isLt; omega⟩
    unfold MComponent.stepSet
    rw [c.stepSplit_two_mul_add_one]
    exact ⟨hq, hacc⟩

/-- Child-slot rank shape of a rule whose step is the standard left/right split:
branch `0` is fresh, branch `1` inherits. -/
lemma stepChildSlotRank (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (j : Fin c.arity) (b : Fin 2)
    (s : Fin (MComponent.step (poolSize := poolSize) nba c x off poolSize' h).arity)
    (hs : (s : ℕ) = splitSlotOf (j : ℕ) b) :
    ((MComponent.step (poolSize := poolSize) nba c x off poolSize' h).rank s).val =
        (c.rank j).val ∨
      ((MComponent.step (poolSize := poolSize) nba c x off poolSize' h).rank s).val =
        poolSize + off + (j : ℕ) := by
  classical
  fin_cases b
  · right
    have hs' : (s : ℕ) = 2 * (j : ℕ) := by simpa using hs
    have hfin : s = ⟨2 * (j : ℕ), by have := j.isLt; omega⟩ :=
      Fin.ext hs'
    rw [hfin]
    change (c.stepRank off poolSize' h
      (⟨2 * (j : ℕ), by have := j.isLt; omega⟩ : Fin (c.arity * 2))).val
        = poolSize + off + (j : ℕ)
    simp [MComponent.stepRank, c.stepSplit_two_mul]
  · left
    have hs' : (s : ℕ) = 2 * (j : ℕ) + 1 := by simpa using hs
    have hfin : s = ⟨2 * (j : ℕ) + 1,
        by have := j.isLt; omega⟩ := Fin.ext hs'
    rw [hfin]
    change (c.stepRank off poolSize' h
      (⟨2 * (j : ℕ) + 1, by have := j.isLt; omega⟩ : Fin (c.arity * 2))).val
        = (c.rank j).val
    simp [MComponent.stepRank, c.stepSplit_two_mul_add_one]

/-- Child-slot shape of the standard rule. -/
def standardChildSlotSpec :
    ChildSlotSpec (standardComponentRule (Q := Q) (Symbol := Symbol)) where
  branchCount := 2
  slotOf := splitSlotOf
  slot_mem := by
    intro poolSize nba c x off poolSize' h j q hq
    simpa only [standardComponentRule] using stepChildSlotMem nba c x off poolSize' h j hq
  slot_rank := by
    intro poolSize nba c x off poolSize' h j b s hs
    simpa only [standardComponentRule] using stepChildSlotRank nba c x off poolSize' h j b s hs

/-- Child-slot shape of the accepting-breakpoint rule. -/
noncomputable def acceptingBreakpointChildSlotSpec (A : Set Q) :
    ChildSlotSpec (acceptingBreakpointComponentRule (Q := Q) (Symbol := Symbol) A) where
  branchCount := 2
  slotOf := splitSlotOf
  slot_mem := by
    intro poolSize nba c x off poolSize' h j q hq
    simpa only [acceptingBreakpointComponentRule] using
      stepChildSlotMem nba c x off poolSize' h j hq
  slot_rank := by
    intro poolSize nba c x off poolSize' h j b s hs
    simpa only [acceptingBreakpointComponentRule] using
      stepChildSlotRank nba c x off poolSize' h j b s hs

/-- Child-slot shape of the deterministic rule: one inherited-rank slot per
position. -/
def deterministicChildSlotSpec :
    ChildSlotSpec (deterministicComponentRule (Q := Q) (Symbol := Symbol)) where
  branchCount := 1
  slotOf := fun j _ => j
  slot_mem := by
    intro poolSize nba c x off poolSize' h j q hq
    refine ⟨0, ⟨(j : ℕ), by simp [deterministicComponentRule]⟩, rfl, ?_⟩
    simpa only [deterministicComponentRule] using hq
  slot_rank := by
    intro poolSize nba c x off poolSize' h j b s hs
    left
    have hfin : s = ⟨(j : ℕ), by simp [deterministicComponentRule]⟩ :=
      Fin.ext hs
    rw [hfin]
    simp [deterministicComponentRule]

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize.GenericHeuristic

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

/-- **Relocated child slot from a `ChildSlotSpec`:** a reduced successor of
source position `j` appears in the relocated pre-slice at one of the rule's
child-slot positions.  The only rule-specific input is the prefix shape of the
relocation: the stepped pre-slice with the wrong states removed, followed by an
arbitrary fresh tail. -/
lemma heuristicChildSlotOfSpec (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (rule : ComponentRule Q Symbol)
    (hrule : (heuristicFamily nba).component.ruleOf i = rule)
    (hspec : ChildSlotSpec rule)
    (hpre : ∃ extra : PreSlice Q,
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
            (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
          ++ extra)
    (j : Fin (s.comps i).arity) {q : Q} (hqprt : q ∈ (extSetup nba).prt i)
    (hq : q ∈ (s.comps i).reducedSucc nba j x) :
    ∃ (pE : ℕ) (hpE : pE <
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (b : Fin hspec.branchCount),
      pE = hspec.slotOf (j : ℕ) b ∧
        q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[pE]'hpE).s := by
  classical
  obtain ⟨extra, hpre⟩ := hpre
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let sc : MComponent Q s.stepPool :=
    rule.step nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = sc := by
    simp only [sc, RawState.stepCompFam, RawState.stepCompOf, hrule]
  obtain ⟨b, t, htval, htmem⟩ :=
    hspec.slot_mem nba (s.comps i) x (s.offset i) s.stepPool hstepb j hq
  have htlt' : (t : ℕ) < sc.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    exact t.isLt
  have hlenStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = sc.toPreSlice.length := by rw [hstepEq]
  have htlt : (t : ℕ) < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [hlenStep]
    exact htlt'
  have hstepMem : q ∈ (sc.toPreSlice[(t : ℕ)]'htlt').s := by
    rw [toPreSlice_getElem]
    exact htmem
  have hmapEq : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
        (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
      = sc.toPreSlice.map
        (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)) := by
    rw [hstepEq]
  have hpE : (t : ℕ) <
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [hpre]
    simp only [List.length_append, List.length_map]
    omega
  refine ⟨(t : ℕ), hpE, b, htval, ?_⟩
  · let F : PreEntry Q → PreEntry Q :=
      fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
    have hchain : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[(t : ℕ)]'hpE
        = F (sc.toPreSlice[(t : ℕ)]'htlt') :=
      (List.getElem_of_eq hpre hpE).trans <|
        (List.getElem_append_left (as := List.map F
          (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice) (bs := extra)
          (by simp only [List.length_map]; exact htlt)).trans <|
          (List.getElem_of_eq
            (congrArg (List.map F) (congrArg MComponent.toPreSlice hstepEq)) _).trans
            (List.getElem_map F)
    rw [hchain]
    exact ⟨hstepMem, fun hW => hW.2 hqprt⟩

end LeanNbadet.Determinize.GenericHeuristic

