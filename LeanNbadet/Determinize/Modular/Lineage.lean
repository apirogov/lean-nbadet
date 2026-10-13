/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition

/-!
# The lineage framework (M5 Layer 3)

The general-`m` completeness analysis needs to know how a tuple's tracked set
`Qt_i` evolves along the modular run, and that in the terminal tuple the
rank-`0` set's lineage is carried.  This module develops that infrastructure:

* `finalComp_Qt_eq` — the exact advance identity
  `Qt_i(n+1) = (setImage(Qt_i(n)) ∪ Wall) ∩ prt i`.

Thesis references: `opt:NNN` = `optimizations.tex`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

variable {Q Symbol : Type*}

/-- **The tracked-set advance identity:** the successor tuple's tracked set is
    the successor image of the current tracked set, unioned with the wrongly
    placed states `Wall`, restricted to the responsibility `prt i`. -/
lemma finalComp_Qt_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).Qt =
      (nba.setImage ((s.comps i).Qt) x
        ∪ Relocate.Wall σ (mStep nba s x).comps (mStep nba s x).buffer) ∩ σ.prt i := by
  have h1 : (finalComp nba s x dec σs i).Qt = ((mReloc nba s x).comps i).Qt :=
    Set.Subset.antisymm (finalComp_Qt_subset nba s x dec σs i)
      (mReloc_Qt_subset_finalComp nba s x dec σs i)
  rw [h1]
  simp only [mReloc, relocate]
  rw [StepState.relocatedComp_Qt]
  congr 1
  congr 1
  simp only [mStep]
  exact MComponent.step_Qt nba (s.comps i) x (s.offset i) s.stepPool _

/-- The successor tracked set is contained in the successor image unioned with
    the wrongly-placed states. -/
lemma finalComp_Qt_subset_union (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).Qt ⊆
      nba.setImage ((s.comps i).Qt) x
        ∪ Relocate.Wall σ (mStep nba s x).comps (mStep nba s x).buffer :=
  (finalComp_Qt_eq nba σ s x dec σs i).le.trans Set.inter_subset_left

/-- Successors of the current tracked set that stay in the responsibility are
    tracked by the successor tuple. -/
lemma image_inter_prt_subset_finalComp_Qt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    nba.setImage ((s.comps i).Qt) x ∩ σ.prt i ⊆ (finalComp nba s x dec σs i).Qt := by
  rw [finalComp_Qt_eq nba σ s x dec σs i]
  exact Set.subset_inter (fun _ h => Or.inl h.1) (fun _ h => h.2)

end LeanNbadet.Determinize
