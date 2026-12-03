/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

import LeanNbadet.Determinize.Modular.Sanity

/-!
# Executable modular `#eval` demos

These prints exercise the executable modular transition on

* the two-SCC `gateNBA` with an explicit two-tuple setup, and
* the thesis running example `Examples.exNBA` with the single-tuple setup.

The machine-checked language statements live in `Modular/Sanity.lean`; this
file is a non-`module` leaf for the same reason as `ExecDemo.lean`.
-/

open LeanNbadet.Determinize
open LeanNbadet.Determinize.Exec

/-- The gate NBA's canonical two-tuple partition, written explicitly so that
    the demo stays computable. -/
def gateSetupE : SetupE (Fin 4) where
  m := 2
  prtE := fun i => if i.val = 0 then {0, 1} else {2, 3}
  prtE_pairwise := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

-- The initial gate macro-state emits priority 1 on the only letter.
example : (MacroStateE.mInitE gateStartE gateSetupE).mPrioE gateSucc gateF () = 3 := by
  decide
#eval (MacroStateE.mInitE gateStartE gateSetupE).mPrioE gateSucc gateF ()

-- Its buffer is empty; both tuples start with a singleton tracked set.
example : (MacroStateE.mTransitionE gateSucc gateF (identityEMergeStrategy (Q := Fin 4))
    (MacroStateE.mInitE gateStartE gateSetupE) ()).buffer = (∅ : Finset (Fin 4)) := by
  decide
#eval (MacroStateE.mTransitionE gateSucc gateF (identityEMergeStrategy (Q := Fin 4))
  (MacroStateE.mInitE gateStartE gateSetupE) ()).buffer

example : ((MacroStateE.mTransitionE gateSucc gateF (identityEMergeStrategy (Q := Fin 4))
    (MacroStateE.mInitE gateStartE gateSetupE) ()).comps ⟨0, by decide⟩).arity = 2 := by
  decide
#eval (MacroStateE.mTransitionE gateSucc gateF (identityEMergeStrategy (Q := Fin 4))
  (MacroStateE.mInitE gateStartE gateSetupE) ()).comps ⟨0, by decide⟩ |>.arity

-- The thesis example's initial modular macro-state emits priority 3.
example : (MacroStateE.mDPAE thesisStartE thesisSucc thesisF
    (identityEMergeStrategy (Q := Fin 6)) (singleSetupE (Fin 6))).prio
    (MacroStateE.mInitE thesisStartE (singleSetupE (Fin 6))) () = 5 := by
  decide
#eval (MacroStateE.mDPAE thesisStartE thesisSucc thesisF
  (identityEMergeStrategy (Q := Fin 6)) (singleSetupE (Fin 6))).prio
  (MacroStateE.mInitE thesisStartE (singleSetupE (Fin 6))) ()
