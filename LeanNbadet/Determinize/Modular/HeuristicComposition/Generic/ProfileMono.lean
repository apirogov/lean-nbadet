/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ProfileMono.Core
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ProfileMono.RightChildGroup
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ProfileMono.ParentProfileSeams

/-!
# Generic profile monotonicity

Public aggregator: `Core` (profile/rank setup), `RightChildGroup` (the
weakened right-child group map correspondence and single-step domination), and
`ParentProfileSeams` (parent-profile seams and the final monotonicity theorem).
-/
