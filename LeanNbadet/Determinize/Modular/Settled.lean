/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.Modular.RankZero

/-!
# The settled-tuple condition (M5 Layer 3, `r = 0` case)

`SettledAt` is the per-step hypothesis under which rank `0` is not red in a
tuple (`mPruneOf_zero_not_red_of_settled`): the tuple is non-empty, some
reduced successor of its leftmost set stays in `prt i`, and its rank pool is
non-trivial.  `hzero_red_of_eventually_settled` turns eventual settledness
into red-finiteness of rank `0`, and `settledAt_of_closed` / `hzero_red_of_closed`
discharge it for a successor-closed (sink) tuple.

Thesis references: `opt:NNN` = `optimizations.tex`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- **The settled-tuple condition at step `n`** for tuple `i`: tuple `i` is
    non-empty, some reduced successor of its leftmost set stays in `prt i`, and
    its rank pool is non-trivial.  This is the per-step hypothesis under which
    rank `0` is not red in tuple `i` (`mPruneOf_zero_not_red_of_settled`). -/
def SettledAt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m) (n : ℕ) : Prop :=
  ∃ (h : 0 < ((mRun nba σs dec (mInit nba σ) w n).comps i).arity),
    (((mRun nba σs dec (mInit nba σ) w n).comps i).reducedSucc nba ⟨0, h⟩ (w n)
        ∩ σ.prt i).Nonempty ∧
    (mRun nba σs dec (mInit nba σ) w n).poolSize
      + (mRun nba σs dec (mInit nba σ) w n).offset i ≠ 0

/-- **`SettledAt` for a closed tuple:** if every successor of a `prt i`-state
    stays in `prt i` (a sink tuple, e.g. a sink SCC in `sccSetup`), and tuple
    `i` is non-empty with a positive pool at every step, then `i` is settled at
    every step. -/
lemma settledAt_of_closed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : ∀ n, 0 < ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hne : ∀ n, (((mRun nba σs dec (mInit nba σ) w n).comps i).sets
      ⟨0, har n⟩).Nonempty)
    (hpool : ∀ n, (mRun nba σs dec (mInit nba σ) w n).poolSize
      + (mRun nba σs dec (mInit nba σ) w n).offset i ≠ 0) :
    ∀ n, SettledAt nba σ σs dec w i n :=
  fun n => ⟨har n,
    reducedSucc_zero_inter_prt_nonempty nba σ (mRun nba σs dec (mInit nba σ) w n)
      i (w n)
      (fun q hq x q' htr => hclosed q ((mRun nba σs dec (mInit nba σ) w n).tracked_subset i hq)
        x q' htr)
      (har n) (hne n) htotal,
    hpool n⟩

/-- The tracked set of tuple `i` is successor-closed at step `n` (weaker than
    `prt i`-closed). -/
def QtClosedAt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m) (n : ℕ) : Prop :=
  ∀ q ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt,
    ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i

/-- **`SettledAt` from a `Qt`-closed tracked set:** if the tracked set of tuple
    `i` is successor-closed at every step and tuple `i` is non-empty with a
    positive pool, then `i` is settled at every step. -/
lemma settledAt_of_QtClosed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hclosed : ∀ n, QtClosedAt nba σ σs dec w i n)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : ∀ n, 0 < ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hne : ∀ n, (((mRun nba σs dec (mInit nba σ) w n).comps i).sets
      ⟨0, har n⟩).Nonempty)
    (hpool : ∀ n, (mRun nba σs dec (mInit nba σ) w n).poolSize
      + (mRun nba σs dec (mInit nba σ) w n).offset i ≠ 0) :
    ∀ n, SettledAt nba σ σs dec w i n :=
  fun n => ⟨har n,
    reducedSucc_zero_inter_prt_nonempty nba σ (mRun nba σs dec (mInit nba σ) w n)
      i (w n) (hclosed n) (har n) (hne n) htotal,
    hpool n⟩

/-- **`hzero_red` from eventual settledness:** if tuple `i` is settled at all
    but finitely many steps, then rank `0` is red in tuple `i` only finitely
    often. -/
lemma hzero_red_of_eventually_settled (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (h : ∀ᶠ n in atTop, SettledAt nba σ σs dec w i n) :
    ∀ᶠ n in atTop,
      0 ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red := by
  refine h.mono ?_
  rintro n ⟨harS, hΔ, hpool⟩
  exact mPruneOf_zero_not_red_of_settled nba σ
    (mRun nba σs dec (mInit nba σ) w n) (w n) i harS hΔ hpool

/-- **`hzero_red` from a `Qt`-closed tracked set:** if the tracked set of tuple
    `i` is successor-closed eventually, then rank `0` is red in tuple `i` only
    finitely often. -/
lemma hzero_red_of_QtClosed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hclosed : ∀ᶠ n in atTop, QtClosedAt nba σ σs dec w i n)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : ∀ n, 0 < ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hne : ∀ n, (((mRun nba σs dec (mInit nba σ) w n).comps i).sets
      ⟨0, har n⟩).Nonempty)
    (hpool : ∀ n, (mRun nba σs dec (mInit nba σ) w n).poolSize
      + (mRun nba σs dec (mInit nba σ) w n).offset i ≠ 0) :
    ∀ᶠ n in atTop,
      0 ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red := by
  refine hzero_red_of_eventually_settled nba σ σs dec w i ?_
  refine hclosed.mono ?_
  intro n hn
  exact ⟨har n,
    reducedSucc_zero_inter_prt_nonempty nba σ (mRun nba σs dec (mInit nba σ) w n)
      i (w n) hn (har n) (hne n) htotal,
    hpool n⟩

/-- **`hzero_red` for a closed tuple:** under the closed-tuple and state
    invariants, rank `0` is red in tuple `i` only finitely often. -/
lemma hzero_red_of_closed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : ∀ n, 0 < ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hne : ∀ n, (((mRun nba σs dec (mInit nba σ) w n).comps i).sets
      ⟨0, har n⟩).Nonempty)
    (hpool : ∀ n, (mRun nba σs dec (mInit nba σ) w n).poolSize
      + (mRun nba σs dec (mInit nba σ) w n).offset i ≠ 0) :
    ∀ᶠ n in atTop,
      0 ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red :=
  hzero_red_of_eventually_settled nba σ σs dec w i
    (Filter.Eventually.of_forall
      (settledAt_of_closed nba σ σs dec w i hclosed htotal har hne hpool))

end LeanNbadet.Determinize
