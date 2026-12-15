/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PoolFrom
public import LeanNbadet.Determinize.Modular.Ambient
public import LeanNbadet.Determinize.Modular.EmptyStore
public import LeanNbadet.Determinize.Modular.RejectingBridge
public import LeanNbadet.Determinize.Modular.SccSetup

/-!
# Modular language capstones

The public language theorems for the abstract modular DPA: the general
SCC-preserving theorem `modular_language_of_nonempty_total`, its canonical
`sccSetup` instance `modular_language_scc`, and the one-tuple regression gate
`mDPA_single_language`.

`modular_language_of_nonempty_total` and `modular_language_scc` are proved
directly in `Modular/PoolFrom.lean` from the thesis profile/rank-stabilization
analysis, never-red finiteness, and the checkpoint-König completeness transfer.
The single-tuple gate `mDPA_single_language` is the empty-store instance
(`modular_language_of_base` in `Modular/EmptyStore.lean`).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState

variable {Q Symbol : Type*}

/-- The single-tuple modular DPA with identity merge recognizes the NBA language,
    through the empty-store (no-buffer/base) admissibility instance. -/
theorem mDPA_single_language (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q)
        (identityMergeStrategy Q)) w
      ↔ ωAcceptor.Accepts nba w :=
  modular_language_of_base nba (ModularSetup.single (Q := Q))
    (identityMergeStrategy Q) w hne htotal (by
      intro c
      refine ⟨⟨0, by simp [ModularSetup.single]⟩, ?_⟩
      intro q _hq
      exact Set.mem_univ q)

end LeanNbadet.Determinize
