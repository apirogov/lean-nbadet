/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.StepCtx.Seam
public import LeanNbadet.Determinize.Correctness.StepCtx.BoundaryFacts
public import LeanNbadet.Determinize.Correctness.StepCtx.RightChild
public import LeanNbadet.Determinize.Correctness.StepCtx.LeftChild

/-!
# The seam context (aggregator)

This module is an aggregator: the content lives in `StepCtx/Seam`,
`StepCtx/BoundaryFacts`, `StepCtx/RightChild` and `StepCtx/LeftChild`.
The module name is kept stable for `Soundness`.

Thesis: the soundness seam (det:1454–1536).
-/

@[expose] public section
