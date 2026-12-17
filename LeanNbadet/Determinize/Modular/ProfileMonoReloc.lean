/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileMonoReloc.ParentProfileSeams
public import LeanNbadet.Determinize.Modular.ProfileMonoReloc.RightChild
public import LeanNbadet.Determinize.Modular.ProfileMonoReloc.Slot

/-!
# Relocate-aware profile monotonicity (global ranks, no tuple closure)

Public aggregator for the faithful modular step analysis at the global rank
scale, split by topic:

- `ProfileMonoReloc/RightChild`: right-child survivor positions and
  parent/root profile monotonicity;
- `ProfileMonoReloc/ParentProfileSeams`: generalized parent-profile all-`≥k` and gap seams;
- `ProfileMonoReloc/Slot`: slot equality/bundle and left-child profile seams.
-/
