/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import LeanNbadet.Determinize.Data.RankTuple
public import LeanNbadet.Determinize.Data.Component
public import LeanNbadet.Determinize.Data.MComponent

/-!
# Core ranked-slice data

The representation shared by the abstract pipeline and its executable mirror.
This module deliberately contains no algorithmic content so later layers do not
depend on the whole pipeline just to mention a pre-slice.
-/

@[expose] public section

namespace LeanNbadet.Determinize

variable {Q : Type*}

/-- A pre-slice entry: a set paired with its tentative rank (before pruning). -/
structure PreEntry (Q : Type*) where
  /-- The set at this position. -/
  s : Set Q
  /-- Its tentative rank before pruning. -/
  r : ℕ

/-- A pre-slice: the result of `step`, before pruning. -/
abbrev PreSlice (Q : Type*) := List (PreEntry Q)

end LeanNbadet.Determinize
