/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import LeanNbadet.Determinize.Modular.Setup
public import LeanNbadet.Determinize.Data.MComponent

/-!
# Relocation data and the stepped state

The relocation sets `U/W₀/Wᵢ/Wall`, circle sets, and the pre-relocation
`StepState`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q : Type*}
variable {Symbol : Type*}

namespace Relocate

variable {Q : Type*} {σ : ModularSetup Q} {poolSize : ℕ}

/-- `U := ⋃ᵢ prt(i)`: all states managed by some tuple. -/
def U (σ : ModularSetup Q) : Set Q := ⋃ i, σ.prt i

/-- `W₀ := B~ ∩ U`: buffer-image states that belong to some tuple (opt:222). -/
def W0 (σ : ModularSetup Q) (Btilde : Set Q) : Set Q := Btilde ∩ U σ

/-- `Wᵢ := Q_{t~ᵢ} \ prt(i)`: wrongly placed states of tuple `i` (opt:223). -/
def Wi (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (i : Fin σ.m) : Set Q := (comps i).Qt \ σ.prt i

/-- `W := W₀ ∪ ⋃ᵢ Wᵢ`: all reached states to (re)place. -/
def Wall (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (Btilde : Set Q) : Set Q := W0 σ Btilde ∪ ⋃ i, Wi σ comps i

/-- The new buffer `B°` (opt:224–225): reached states outside every `prt(i)`.
    `Bcircle_eq` shows the equivalent closed form `(B~ ∪ ⋃ᵢ Wᵢ) ∩ Uᶜ`. -/
def Bcircle (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (Btilde : Set Q) : Set Q :=
  (Btilde \ W0 σ Btilde) ∪ ((⋃ i, Wi σ comps i) \ U σ)

/-- `Wᵢ` as a complement intersection. -/
lemma Wi_eq (comps : Fin σ.m → MComponent Q poolSize) (i : Fin σ.m) :
    Wi σ comps i = (comps i).Qt ∩ (σ.prt i)ᶜ := by
  ext q; simp [Wi]

/-- Membership in `W₀`. -/
lemma mem_W0 {Btilde : Set Q} {q : Q} :
    q ∈ W0 σ Btilde ↔ q ∈ Btilde ∧ q ∈ U σ := by
  simp [W0]

/-- **Buffer identity (opt:224):** `B° = (B~ ∪ ⋃ᵢ Wᵢ) ∩ Uᶜ`. -/
lemma Bcircle_eq (comps : Fin σ.m → MComponent Q poolSize) (Btilde : Set Q) :
    Bcircle σ comps Btilde = (Btilde ∪ ⋃ i, Wi σ comps i) ∩ (U σ)ᶜ := by
  ext q
  simp only [Bcircle, W0, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff,
    Set.mem_iUnion, Set.mem_compl_iff]
  constructor
  · rintro (⟨hB, hnot⟩ | ⟨⟨i, hWi⟩, hnotU⟩)
    · exact ⟨Or.inl hB, fun hU => hnot ⟨hB, hU⟩⟩
    · exact ⟨Or.inr ⟨i, hWi⟩, hnotU⟩
  · rintro ⟨hB | ⟨i, hWi⟩, hnotU⟩
    · exact Or.inl ⟨hB, fun h => hnotU h.2⟩
    · exact Or.inr ⟨⟨i, hWi⟩, hnotU⟩

/-- The kept part of tuple `i`'s sets: `S~ᵢⱼ \ Wᵢ`. -/
def Scircle (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (i : Fin σ.m) (j : Fin (comps i).arity) : Set Q :=
  (comps i).sets j \ Wi σ comps i

/-- **`S_circle` as a responsibility intersection:** the kept part of a set is
    exactly its states in `prt i` (states outside the responsibility are the
    wrongly-placed ones removed by `Wᵢ`). -/
lemma Scircle_eq_inter_prt (comps : Fin σ.m → MComponent Q poolSize) (i : Fin σ.m)
    (j : Fin (comps i).arity) :
    Scircle σ comps i j = (comps i).sets j ∩ σ.prt i := by
  ext q
  rw [Scircle, Wi_eq]
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
  constructor
  · rintro ⟨hq, hnot⟩
    refine ⟨hq, ?_⟩
    by_contra hprt
    exact hnot ⟨Set.mem_iUnion.mpr ⟨j, hq⟩, hprt⟩
  · rintro ⟨hq, hprt⟩
    exact ⟨hq, fun h => h.2 hprt⟩

/-- The kept part of a set is a subset of the original set. -/
lemma Scircle_subset (comps : Fin σ.m → MComponent Q poolSize) (i : Fin σ.m)
    (j : Fin (comps i).arity) :
    Scircle σ comps i j ⊆ (comps i).sets j := by
  rw [Scircle_eq_inter_prt]; exact Set.inter_subset_left

/-- The fresh rightmost set of tuple `i` (opt:229–230): reached states of
    `prt(i)` that tuple `i` does not already track. -/
def Snew (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (Btilde : Set Q) (i : Fin σ.m) : Set Q :=
  (Wall σ comps Btilde ∩ σ.prt i) \ (comps i).Qt

/-- **Tuple identity (opt:227–230):** after relocate, tuple `i` tracks exactly
    `(Q_{t~ᵢ} ∪ W) ∩ prt(i)` — its own states in `prt(i)` plus the placed
    states of `W` that belong to `prt(i)`. -/
lemma Qt_after (comps : Fin σ.m → MComponent Q poolSize) (Btilde : Set Q)
    (i : Fin σ.m) :
    (⋃ j, Scircle σ comps i j) ∪ Snew σ comps Btilde i
      = ((comps i).Qt ∪ Wall σ comps Btilde) ∩ σ.prt i := by
  have h1 : (⋃ j, Scircle σ comps i j) = (comps i).Qt \ Wi σ comps i := by
    ext q
    simp only [Scircle, Set.mem_iUnion, Set.mem_sdiff, MComponent.mem_Qt]
    constructor
    · rintro ⟨j, hq, hnot⟩; exact ⟨⟨j, hq⟩, hnot⟩
    · rintro ⟨⟨j, hq⟩, hnot⟩; exact ⟨j, hq, hnot⟩
  have h2 : (comps i).Qt \ Wi σ comps i = (comps i).Qt ∩ σ.prt i := by
    ext q
    simp only [Wi, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have h3 : ((comps i).Qt ∩ σ.prt i) ∪
        ((Wall σ comps Btilde ∩ σ.prt i) \ (comps i).Qt)
      = ((comps i).Qt ∪ Wall σ comps Btilde) ∩ σ.prt i := by
    ext q
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [h1, h2]
  simp only [Snew]
  exact h3

end Relocate

/-! ## Assembling `relocate` into a modular macro-state (opt:209–252) -/

/-- **Intermediate state after `step`, before `relocate`** (opt:216–221):
    per-tuple components with possibly misplaced states, the buffer image
    `B~`, and global rank injectivity (the modular `step` allocates fresh
    ranks globally).  Cross-tuple set disjointness is *not* assumed — the
    same state can be reached from different tuples. -/
structure StepState (Q : Type*) (σ : ModularSetup Q) where
  /-- Size of the shared rank pool after `step`. -/
  poolSize : ℕ
  /-- The stepped components, before relocation. -/
  comps : Fin σ.m → MComponent Q poolSize
  /-- The step image of the buffer, `B~`. -/
  buffer : Set Q
  rank_disjoint : ∀ i j : Fin σ.m, i ≠ j → Disjoint (comps i).rankSet (comps j).rankSet

namespace StepState

variable {σ : ModularSetup Q} (t : StepState Q σ)

/-- The set tuple of the relocated component: kept sets minus `Wᵢ`, then the
    fresh rightmost set `S_new`. -/
def relocatedSets (i : Fin σ.m) (j : Fin ((t.comps i).arity + 1)) : Set Q :=
  Fin.lastCases (Relocate.Snew σ t.comps t.buffer i)
    (fun j' => Relocate.Scircle σ t.comps i j') j

/-- The rank function of the relocated component: kept ranks, then the fresh
    rank `poolSize + i` for the rightmost set (opt:232–233: "assigned some
    fresh rank higher than all currently assigned ranks"). -/
def relocatedRank (i : Fin σ.m) (j : Fin ((t.comps i).arity + 1)) :
    Fin (t.poolSize + σ.m) :=
  Fin.lastCases ⟨t.poolSize + i, by have := i.isLt; omega⟩
    (fun j' => Fin.castLE (Nat.le_add_right t.poolSize σ.m) ((t.comps i).rank j')) j

@[simp] lemma relocatedSets_last (i : Fin σ.m) :
    relocatedSets t i (Fin.last (t.comps i).arity) =
      Relocate.Snew σ t.comps t.buffer i := by
  simp only [relocatedSets]
  rw [Fin.lastCases_last]

@[simp] lemma relocatedSets_castSucc (i : Fin σ.m) (j' : Fin (t.comps i).arity) :
    relocatedSets t i (Fin.castSucc j') = Relocate.Scircle σ t.comps i j' := by
  simp only [relocatedSets]
  rw [Fin.lastCases_castSucc]

/-- The kept sets of the relocated tuple are the responsibility intersections
    `S_j ∩ prt i`. -/
lemma relocatedSets_castSucc_eq_inter (i : Fin σ.m) (j : Fin (t.comps i).arity) :
    t.relocatedSets i (Fin.castSucc j) = (t.comps i).sets j ∩ σ.prt i := by
  rw [StepState.relocatedSets_castSucc, Relocate.Scircle_eq_inter_prt]

/-- When tuple `i` has no wrongly-placed states (`Wᵢ = ∅`, the settled regime),
    the relocated kept sets are the original sets unchanged. -/
lemma relocatedSets_castSucc_of_Wi_eq_empty (i : Fin σ.m)
    (hW : Relocate.Wi σ t.comps i = ∅) (j : Fin (t.comps i).arity) :
    t.relocatedSets i (Fin.castSucc j) = (t.comps i).sets j := by
  rw [StepState.relocatedSets_castSucc, Relocate.Scircle, hW, Set.sdiff_empty]

@[simp] lemma relocatedRank_last (i : Fin σ.m) :
    relocatedRank t i (Fin.last (t.comps i).arity) =
      ⟨t.poolSize + i, by have := i.isLt; omega⟩ := by
  simp only [relocatedRank]
  rw [Fin.lastCases_last]

@[simp] lemma relocatedRank_castSucc (i : Fin σ.m) (j' : Fin (t.comps i).arity) :
    relocatedRank t i (Fin.castSucc j') =
      Fin.castLE (Nat.le_add_right t.poolSize σ.m) ((t.comps i).rank j') := by
  simp only [relocatedRank]
  rw [Fin.lastCases_castSucc]

/-- The relocated component for tuple `i`. -/
def relocatedComp (i : Fin σ.m) : MComponent Q (t.poolSize + σ.m) where
  arity := (t.comps i).arity + 1
  sets := relocatedSets t i
  rank := relocatedRank t i
  rank_injective := by
    intro j k h
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => rfl
      | cast k' =>
        exfalso
        have hv := congrArg Fin.val h
        simp only [relocatedRank_last, relocatedRank_castSucc, Fin.val_castLE] at hv
        have := (t.comps i).rank k' |>.isLt
        omega
    | cast j' =>
      cases k using Fin.lastCases with
      | last =>
        exfalso
        have hv := congrArg Fin.val h
        simp only [relocatedRank_last, relocatedRank_castSucc, Fin.val_castLE] at hv
        have := (t.comps i).rank j' |>.isLt
        omega
      | cast k' =>
        have hv := congrArg Fin.val h
        simp only [relocatedRank_castSucc, Fin.val_castLE] at hv
        have hjk : j' = k' := (t.comps i).rank_injective (Fin.ext hv)
        rw [hjk]
  disjoint := by
    intro j k hjk
    have hbase : Disjoint (t.comps i).Qt (t.comps i).Qtᶜ := by
      rw [Set.disjoint_left]
      intro q hq hq'
      exact hq' hq
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => exact absurd rfl hjk
      | cast k' =>
        simp only [relocatedSets_last, relocatedSets_castSucc]
        refine Disjoint.mono ?_ ?_ hbase.symm
        · intro q hq; exact ((Set.mem_sdiff q).mp hq).2
        · exact Set.Subset.trans Set.sdiff_subset
            (Set.subset_iUnion (fun j => (t.comps i).sets j) k')
    | cast j' =>
      cases k using Fin.lastCases with
      | last =>
        simp only [relocatedSets_last, relocatedSets_castSucc]
        refine Disjoint.mono ?_ ?_ hbase
        · exact Set.Subset.trans Set.sdiff_subset
            (Set.subset_iUnion (fun j => (t.comps i).sets j) j')
        · intro q hq; exact ((Set.mem_sdiff q).mp hq).2
      | cast k' =>
        simp only [relocatedSets_castSucc]
        refine Disjoint.mono Set.sdiff_subset Set.sdiff_subset ?_
        exact (t.comps i).disjoint j' k' (fun heq => hjk (by rw [heq]))

/-- Membership in a relocated component's tracked set. -/
lemma mem_relocatedComp_Qt {i : Fin σ.m} {q : Q} :
    q ∈ (t.relocatedComp i).Qt ↔
      q ∈ (⋃ j' : Fin (t.comps i).arity, Relocate.Scircle σ t.comps i j') ∨
        q ∈ Relocate.Snew σ t.comps t.buffer i := by
  rw [MComponent.mem_Qt]
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last => exact Or.inr (by simpa only [relocatedComp, relocatedSets_last] using hj)
    | cast j' =>
      exact Or.inl (Set.mem_iUnion.mpr
        ⟨j', by simpa only [relocatedComp, relocatedSets_castSucc] using hj⟩)
  · rintro (h | hnew)
    · rcases Set.mem_iUnion.mp h with ⟨j', hj⟩
      exact ⟨Fin.castSucc j', by simpa only [relocatedComp, relocatedSets_castSucc] using hj⟩
    · exact ⟨Fin.last _, by simpa only [relocatedComp, relocatedSets_last] using hnew⟩

/-- **Tuple identity:** after relocate, tuple `i` tracks exactly
    `(Q_{t~ᵢ} ∪ W) ∩ prt(i)` (`Relocate.Qt_after`). -/
lemma relocatedComp_Qt (i : Fin σ.m) :
    (t.relocatedComp i).Qt =
      ((t.comps i).Qt ∪ Relocate.Wall σ t.comps t.buffer) ∩ σ.prt i := by
  ext q
  rw [mem_relocatedComp_Qt, ← Relocate.Qt_after, Set.mem_union]

/-- **`relocate` tracks every reached state**: a state of the stepped tuples or
    of the buffer image ends up in its responsible tuple's relocated component,
    and in the new buffer if it belongs to no responsibility. -/
lemma relocate_tracks (t : StepState Q σ) {q' : Q}
    (hq' : q' ∈ t.buffer ∪ ⋃ j, (t.comps j).Qt) :
    (∀ j : Fin σ.m, q' ∈ σ.prt j → q' ∈ (t.relocatedComp j).Qt) ∧
    (q' ∉ Relocate.U σ → q' ∈ Relocate.Bcircle σ t.comps t.buffer) := by
  rw [Set.mem_union] at hq'
  constructor
  · intro j hj
    rw [t.relocatedComp_Qt]
    refine ⟨?_, hj⟩
    rcases hq' with hb | hcomp
    · right
      exact Or.inl ⟨hb, Set.mem_iUnion.mpr ⟨j, hj⟩⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcomp
      by_cases hij : i = j
      · left
        subst hij
        exact hi
      · right
        refine Or.inr (Set.mem_iUnion.mpr ⟨i, hi, ?_⟩)
        intro hpi
        exact (Set.disjoint_left.mp (σ.prt_disjoint i j hij) hpi) hj
  · intro hnotU
    rcases hq' with hb | hcomp
    · left
      exact ⟨hb, fun hw0 => hnotU hw0.2⟩
    · right
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcomp
      refine ⟨Set.mem_iUnion.mpr ⟨i, hi, ?_⟩, hnotU⟩
      intro hpi
      exact hnotU (Set.mem_iUnion.mpr ⟨i, hpi⟩)

end StepState

end LeanNbadet.Determinize
