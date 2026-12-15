/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Correctness.Hpsi

/-!
# Modular profile monotonicity

The modular soundness analysis (`Accepts nba w → ∃ i N, TailSound …`) runs the
base `lem:nba_to_dpa` argument on the tracked run's rank-profile inside its
terminal tuple.  This module introduces the modular `profileAt` (the
rank-profile of the tracked run-state at time `n` in tuple `i`) and its basic
plumbing, mirroring the base `profileAtσ`.

Thesis references: `opt:216–273`, `det:1348–1372`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

namespace MacroState

open LeanNbadet.Determinize.Soundness

end MacroState

open LeanNbadet.Determinize.Soundness MacroState

attribute [local instance] Classical.propDecidable

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize

open LeanNbadet.Determinize.Soundness


end LeanNbadet.Determinize
