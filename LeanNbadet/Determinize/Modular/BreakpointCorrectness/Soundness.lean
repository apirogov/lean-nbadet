/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Infrastructure

/-!
# Breakpoint reach and soundness

Reachability and the accepting-breakpoint soundness layer, separated from the
relocation/tracking infrastructure and the final merge/priority assembly.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

namespace BreakpointSound

open Filter

variable {Q Symbol : Type*}

end BreakpointSound

namespace MComponent

variable {poolSize : ℕ}

end MComponent

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState
end LeanNbadet.Determinize
