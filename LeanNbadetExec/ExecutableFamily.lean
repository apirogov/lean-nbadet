/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.ExecutableFamily.Core
public import LeanNbadetExec.ExecutableFamily.Correspondence

/-!
# Executable heuristic family

Public aggregator for the executable family-state mirror and rule-kind
correspondence (`ExecutableFamily/Core.lean`) and the executable strategy/run
correspondence (`ExecutableFamily/Correspondence.lean`).  The abstract per-rule
soundness lives in the `HeuristicComposition` chain.
-/
