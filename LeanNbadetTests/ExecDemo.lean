/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

import LeanNbadet.Determinize.Exec
import LeanNbadet.Determinize.Examples

/-!
# Executable `#eval` demos (deliberately a non-`module` leaf)

These prints are demos; the machine-checked statements live in `Exec` and
`Examples`.  This file is a non-`module` leaf on purpose: it may import
module-system files (the rest of the library is module-based), just not the
other way around, and the classic interpreter keeps `#eval` working without
native precompilation.  The module system's one-way restriction is why the
demos cannot stay in `Exec.lean` itself.
-/

open LeanNbadet.Determinize
open LeanNbadet.Determinize.Exec

-- Print the step slice (mirror of the thesis's pre-slice table).
example : (stepE exδ exF exInit ()).length = 12 := by decide
example : (stepE exδ exF exInit ()).map (fun e => (e.s, e.r)) =
    [({2}, 6), ({1}, 2), ({3}, 7), (∅, 4), (∅, 8), (∅, 1),
      ({5}, 9), (∅, 5), (∅, 10), ({4}, 3), (∅, 11), ({0}, 0)] := by decide
#eval (stepE exδ exF exInit ()).map (fun e => (e.s, e.r))

-- Print the pruned slice and the signals.
example : (pruneE (stepE exδ exF exInit ())).priority = 4 := by decide
#eval let pr := pruneE (stepE exδ exF exInit ())
      (pr.slice.map (fun e => (e.s, e.r)), pr.green, pr.red, pr.domRank, pr.priority)

-- Print the normalized component slot sets and dense ranks.
example : (transitionE exδ exF exInit ()).1.map (fun e => (e.s, e.r)) =
    [({2}, 5), ({1}, 2), ({3}, 1), ({5}, 4), ({4}, 3), ({0}, 0)] := by decide
#eval (transitionE exδ exF exInit ()).1.map (fun e => (e.s, e.r))

-- Print the emitted priority of the example transition.
example : (transitionE exδ exF exInit ()).2 = 4 := by decide
#eval (transitionE exδ exF exInit ()).2

-- Run the example four transitions deep (word `x x x x`).
example : (runE exδ exF exInitSlice (by decide) [(), (), (), ()]).map
    (fun r => r.2) = [4, 4, 4, 4] := by decide
#eval (runE exδ exF exInitSlice (by decide) [(), (), (), ()]).map
  (fun r => (r.1.map (fun e => (e.s, e.r)), r.2))

-- The canonical example's DPA transition and priority agree with the mirror.
-- Kernel reduction of the full `determinizeE` priority exceeds the practical
-- heartbeat budget, so this one stays a demo rather than a regression test.
#eval ((determinizeE (Q := Fin 6) (Symbol := Unit) Examples.exNBA exInitSlice (by decide)
    (decTr := fun q _ q' => inferInstanceAs (Decidable ((q, q') ∈ Examples.exEdges)))
    (decAcc := fun q => inferInstanceAs (Decidable (q ∈ Examples.exAccept)))).prio
    ⟨exInitSlice, by decide⟩ ())

-- Reachable states of the example after `n` steps (it stabilizes at 2).
-- This is also a demo: kernel reduction over `reach` is too expensive.
#eval (reach exδ exF ⟨exInitSlice, by decide⟩ 4).card
