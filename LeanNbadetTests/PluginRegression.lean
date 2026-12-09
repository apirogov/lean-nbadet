/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginChecks
public import LeanNbadet.Determinize.Modular.DeterministicSCC

/-!
# Concrete regressions for the plugin rule instances

Small executable checks that the deterministic, breakpoint and rejecting rules
have the intended local behaviour on a one-set component.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

/-- A one-state self-loop Büchi automaton on `Fin 2`, accepting state `0`. -/
def regressionNBA : NA.Buchi (Fin 2) Unit where
  Tr := fun q _ q' => q' = q
  start := {0}
  accept := {0}

/-- The one-set component `({0}, rank 0)`. -/
def regressionComp : MComponent (Fin 2) 1 where
  arity := 1
  sets := fun _ => {0}
  rank := fun _ => ⟨0, by omega⟩
  rank_injective := by
    intro a b _
    exact Subsingleton.elim a b
  disjoint := by
    intro a b hab
    exact absurd (Subsingleton.elim a b) hab

lemma regressionComp_Qt : regressionComp.Qt = ({0} : Set (Fin 2)) := by
  simp [regressionComp, MComponent.Qt]

/-- A component with no tracked set. -/
def emptyRegressionComp : MComponent (Fin 2) 1 where
  arity := 0
  sets := fun j => Fin.elim0 j
  rank := fun j => Fin.elim0 j
  rank_injective := by intro a; exact Fin.elim0 a
  disjoint := by intro a; exact Fin.elim0 a

lemma emptyRegressionComp_Qt : emptyRegressionComp.Qt = (∅ : Set (Fin 2)) := by
  simp [emptyRegressionComp, MComponent.Qt]

/-- The deterministic rule keeps the successor set and the arity. -/
lemma regression_deterministic_step :
    ((deterministicComponentRule (Q := Fin 2) (Symbol := Unit)).step
        regressionNBA regressionComp () 0 2 (by simp [regressionComp])).arity = 1 := rfl

lemma regression_deterministic_step_sets :
    ((deterministicComponentRule (Q := Fin 2) (Symbol := Unit)).step
        regressionNBA regressionComp () 0 2 (by simp [regressionComp])).sets
      ⟨0, by simp [regressionComp]⟩
      = ({0} : Set (Fin 2)) := by
  ext q
  fin_cases q <;> simp [deterministicComponentRule, MComponent.reducedSucc,
    RankTuple.reducedSucc, RankTuple.leftUnion,
    regressionComp, regressionNBA, LTS.setImage, LTS.image]

/-- The breakpoint rule releases the store when the track set is empty. -/
lemma regression_breakpoint_release :
    (breakpointRelocateStore emptyRegressionComp ∅ ({1} : Set (Fin 2))
        ({1} : Set (Fin 2)) 1 2 (by omega) (by omega) (by omega)
        (by simp [emptyRegressionComp_Qt])).2
      = (∅, ({1} : Set (Fin 2))) :=
  breakpointRelocateStore_snd_of_empty emptyRegressionComp ∅ {1} {1} 1 2
    (by omega) (by omega) (by omega) (by simp [emptyRegressionComp_Qt])
    emptyRegressionComp_Qt

lemma regression_breakpoint_defer :
    (breakpointRelocateStore regressionComp ∅ ({1} : Set (Fin 2))
        ({1} : Set (Fin 2)) 1 2 (by omega) (by omega) (by omega)
        (by simp [regressionComp_Qt])).2
      = (({1} : Set (Fin 2)), ∅) := by
  apply breakpointRelocateStore_snd_of_nonempty (hQt := by
    rw [regressionComp_Qt]
    simp)

/-- The rejecting store keeps rejecting states and drops states entering the
    active union. -/
lemma regression_rejecting_relocate :
    (rejectingStoreRule (Q := Fin 2) (Symbol := Unit)).relocate
        ({0, 1} : Set (Fin 2)) {0} ({1} : Set (Fin 2)) {0}
      = ({1} : Set (Fin 2)) := by
  ext q
  fin_cases q <;> simp [rejectingStoreRule]


/-- The one-state self-loop NBA is deterministic on all states. -/
lemma regression_deterministicOn :
    DeterministicOn regressionNBA (Set.univ : Set (Fin 2)) := by
  intro q _ x q1 q2 h1 h2
  simpa [regressionNBA] using h1.trans h2.symm

/-- Its iterated successor set of `{0}` is always `{0}`. -/
lemma regression_iterImage (n : ℕ) :
    iterImage regressionNBA (Set.univ : Set (Fin 2)) ({0} : Set (Fin 2)) () n
      = ({0} : Set (Fin 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterImage, ih]
    ext q
    fin_cases q <;> simp [regressionNBA, LTS.setImage, LTS.image]

/-- Consequently there is an internal run on the repeated letter. -/
lemma regression_iterImage_run :
    ∃ u : ℕ → Fin 2, u 0 ∈ ({0} : Set (Fin 2)) ∧
      (∀ n, u n ∈ (Set.univ : Set (Fin 2))) ∧
      ∀ n, regressionNBA.Tr (u n) () (u (n + 1)) := by
  apply exists_run_of_iterImage_nonempty (D := (Set.univ : Set (Fin 2)))
    (S := ({0} : Set (Fin 2))) (x := ())
  · intro q _; exact Set.mem_univ q
  · intro n
    rw [regression_iterImage]
    exact ⟨0, rfl⟩


/-- The repaired breakpoint rule uses the standard step. -/
lemma regression_sound_breakpoint_step (nba : NA.Buchi (Fin 2) Unit)
    {poolSize : ℕ} (c : MComponent (Fin 2) poolSize) (x : Unit)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (soundBreakpointComponentRule (Q := Fin 2) (Symbol := Unit)).step nba c x off
        poolSize' h = MComponent.step nba c x off poolSize' h := rfl

/-- Its green signal is acceptance-aware. -/
lemma regression_sound_breakpoint_signals (nba : NA.Buchi (Fin 2) Unit)
    (pr : PruneResult (Fin 2)) :
    (soundBreakpointComponentRule (Q := Fin 2) (Symbol := Unit)).signals nba pr
      = ({r : ℕ | ∃ e ∈ pr.slice, e.r = r ∧ ∃ q ∈ e.s, q ∈ nba.accept}, pr.red) := rfl



end LeanNbadet.Determinize
