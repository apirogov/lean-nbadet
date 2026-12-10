/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Exec.Core
public import LeanNbadet.Determinize.Exec.Strategies

/-!
# Executable mirror of the construction pipeline

Aggregator for the executable finite-data mirror (`Exec/Core.lean`), its
bridges to the abstract pipeline, and the executable merge strategies and
generic construction (`Exec/Strategies.lean`).  The abstract pipeline is in
`Pipeline.lean` / `MergeTheory.lean` / `Normalize.lean`; the executable
`#eval` demos live in `LeanNbadetTests/ExecDemo.lean`.
-/
