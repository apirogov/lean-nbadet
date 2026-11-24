/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFamily

/-!
# Rank blocks

A tuple's ranks occupy a reserved half-open interval of the shared rank pool.
These predicates are the decomposed rank-disjointness interface: step ranks
either inherit an old block rank or use a fresh rank from the tuple's reserved
step block, and relocation only preserves old ranks or appends the tuple's
fresh `stepPool + i` rank.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*} {poolSize : ℕ}

end LeanNbadet.Determinize
