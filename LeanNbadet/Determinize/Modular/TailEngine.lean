/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.TailEngine.Analysis
public import LeanNbadet.Determinize.Modular.TailEngine.ChildSlot
public import LeanNbadet.Determinize.Modular.TailEngine.ProfileMono

/-!
# Direct modular tail engine

Public aggregator for the thesis-faithful direct correctness analysis of the
modular DPA, split by topic:

- `TailEngine/Analysis`: run/event facts, rank density, tail transfer, and the
  checkpoint-König transfer;
- `TailEngine/ProfileMono`: global-dense profile monotonicity;
- `TailEngine/ChildSlot`: generalized left-child child-slot machinery.

This direct proof chain does not go through the generic heuristic engine.
-/
