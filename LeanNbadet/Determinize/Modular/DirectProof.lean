/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.DirectProof.Analysis
public import LeanNbadet.Determinize.Modular.DirectProof.ChildSlot
public import LeanNbadet.Determinize.Modular.DirectProof.ProfileMono

/-!
# Direct modular correctness proof

Public aggregator for the thesis-faithful direct analysis of the modular DPA
(`opt:273–276`), split by topic:

- `DirectProof/Analysis`: run/event facts, rank density, soundness and
  completeness transfer, and the checkpoint-König transfer;
- `DirectProof/ProfileMono`: global-dense rank-profile monotonicity;
- `DirectProof/ChildSlot`: generalized left-child group machinery.

This direct proof chain does not go through the generic heuristic family
analysis.
-/
