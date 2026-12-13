/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.State
public import LeanNbadet.Determinize.Correctness.ProfileTheory
public import LeanNbadet.Determinize.Correctness.RankTreeCore

/-!
# Modular rank-profile order (M5 Layer 3, route B)

The `profileLT`-order on `MComponent` rank-profiles corresponds to the
left-to-right position order (`rp_idx`), mirroring the base `RankTree.rp_idx`.
This is the key lemma for the soundness monotonicity (`profile_monotone`).

Thesis references: `det:1367–1372`, `det:1454–1532`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open LeanNbadet.Determinize.Soundness

namespace RankTuple

variable {Q : Type*} {p₁ p₂ : ℕ}

end RankTuple

end LeanNbadet.Determinize
