/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.PruneFacts

/-!
# Rank-0 prune scan

The prune green/red signals at rank `0` depend only on the sequence of
`(nonempty?, rank = 0?)` bits of the pre-slice, not on the positive ranks.
This file records the corresponding scan functions and their specification.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q : Type*}

/-- Encode a pre-slice entry by its nonemptiness and whether its rank is `0`. -/
def zeroBit [dec : ∀ s : Set Q, Decidable s.Nonempty] (e : PreEntry Q) : Bool × Bool :=
  (decide e.s.Nonempty, decide (e.r = 0))

/-- Whether rank `0` is emitted in the pruned slice by the walk on bit-coded
    entries. -/
def zeroSliceAux : List (Bool × Bool) → Option Bool → Bool → Bool → Bool
  | [], held, tr, acc => acc || held.elim false (fun h => h || tr)
  | (false, z) :: rest, held, tr, acc => zeroSliceAux rest held (tr || z) acc
  | (true, z) :: rest, none, _tr, acc => zeroSliceAux rest (some z) false acc
  | (true, z) :: rest, some h, tr, acc =>
      zeroSliceAux rest (some z) false (acc || h || tr)

/-- Whether any entry has rank `0`. -/
def zeroImgAux : PreSlice Q → Bool → Bool
  | [], acc => acc
  | e :: rest, acc => zeroImgAux rest (acc || decide (e.r = 0))

/-- Whether any empty entry has rank `0`. -/
def zeroEmptyAux [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    PreSlice Q → Bool → Bool
  | [], acc => acc
  | e :: rest, acc =>
      zeroEmptyAux rest (acc || (!decide e.s.Nonempty && decide (e.r = 0)))

lemma minD_cons_eq_zero {x : ℕ} {l : List ℕ} :
    (x :: l).minD x = 0 ↔ x = 0 ∨ 0 ∈ l := by
  constructor
  · intro h
    have hmem := List.minD_mem (d := x) (x := x) l
    rw [h] at hmem
    rcases List.mem_cons.mp hmem with hx | hl
    · exact Or.inl hx.symm
    · exact Or.inr hl
  · rintro (rfl | hl)
    · exact Nat.le_antisymm
        (List.minD_le_of_mem 0 (0 :: l) 0 (List.mem_cons_self))
        (Nat.zero_le _)
    · exact Nat.le_antisymm
        (List.minD_le_of_mem x (x :: l) 0 (List.mem_cons_of_mem _ hl))
        (Nat.zero_le _)


lemma zeroEmptyAux_spec [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (ps : PreSlice Q) (acc : Bool) :
    zeroEmptyAux ps acc = true ↔
      acc = true ∨ ∃ e ∈ ps, ¬ e.s.Nonempty ∧ e.r = 0 := by
  classical
  induction ps generalizing acc with
  | nil => simp [zeroEmptyAux]
  | cons e rest ih =>
    by_cases he : e.s.Nonempty
    · simp [zeroEmptyAux, he, ih]
    · simp [zeroEmptyAux, he, ih]
      tauto

lemma zeroImgAux_spec (ps : PreSlice Q) (acc : Bool) :
    zeroImgAux ps acc = true ↔
      acc = true ∨ ∃ e ∈ ps, e.r = 0 := by
  induction ps generalizing acc with
  | nil => simp [zeroImgAux]
  | cons e rest ih =>
    by_cases he : e.r = 0
    · simp [zeroImgAux, he, ih]
    · simp [zeroImgAux, he, ih]

lemma decide_mem_cons_zero (x : ℕ) (l : List ℕ) :
    decide (0 ∈ x :: l) = decide (x = 0) || decide (0 ∈ l) := by
  by_cases hx : x = 0 <;> by_cases hl : 0 ∈ l <;>
    simp [List.mem_cons, hx, hl, eq_comm]

lemma minD_zero_decide_eq {h1 h2 : ℕ} {tr1 tr2 : List ℕ}
    (hz : decide (h1 = 0) = decide (h2 = 0))
    (htr : decide (0 ∈ tr1) = decide (0 ∈ tr2)) :
    decide ((h1 :: tr1).minD h1 = 0)
      = decide ((h2 :: tr2).minD h2 = 0) := by
  have hziff : h1 = 0 ↔ h2 = 0 := by simpa [decide_eq_decide] using hz
  have htriff : 0 ∈ tr1 ↔ 0 ∈ tr2 := by simpa [decide_eq_decide] using htr
  simp only [decide_eq_decide, minD_cons_eq_zero]
  tauto

/-- Prop-valued scan on bit-coded entries for rank `0` emitted into the pruned slice. -/
def zeroSliceBits : List (Bool × Bool) → Option Bool → Bool → Prop
  | [], none, _ => False
  | [], some h, tr => h = true ∨ tr = true
  | (false, z) :: rest, held, tr => zeroSliceBits rest held (tr || z)
  | (true, z) :: rest, none, _tr => zeroSliceBits rest (some z) false
  | (true, z) :: rest, some h, tr =>
      (h = true ∨ tr = true) ∨ zeroSliceBits rest (some z) false

/-- Prop-valued scan for rank `0` emitted into the pruned slice. -/
def zeroSliceP [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (ps : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ) : Prop :=
  zeroSliceBits (ps.map (zeroBit (Q := Q)))
    (held.map (fun e => decide (e.r = 0))) (decide (0 ∈ tr))

lemma pruneWalk_slice_zero_iff (ps : PreSlice Q) (held : Option (PreEntry Q))
    (tr : List ℕ) (ac : PruneWalkResult Q) [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    0 ∈ (pruneWalk ps held tr ac).sliceRev.map (·.r) ↔
      0 ∈ ac.sliceRev.map (·.r) ∨ zeroSliceP ps held tr := by
  induction ps generalizing held tr ac with
  | nil =>
    cases held with
    | none => simp [pruneWalk, zeroSliceP, zeroSliceBits]
    | some e =>
      simp only [pruneWalk, zeroSliceP, zeroSliceBits, Option.map_some,
        List.map_cons, List.map_nil, List.mem_cons, decide_eq_true_eq]
      rw [show (0 = List.minD e.r (e.r :: tr)) ↔
          (List.minD e.r (e.r :: tr) = 0) from eq_comm, minD_cons_eq_zero]
      tauto
  | cons e rest ih =>
    by_cases he : e.s.Nonempty
    · cases held with
      | none =>
        have h := ih (some e) []
          (⟨ac.sliceRev, ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩ : PruneWalkResult Q)
        simpa [pruneWalk, zeroSliceP, zeroSliceBits, zeroBit, Option.map_some, he,
        decide_mem_cons_zero, eq_comm, or_assoc, or_left_comm, or_comm] using h
      | some h =>
        have h := ih (some e) []
          (⟨⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
            ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩ : PruneWalkResult Q)
        simpa [pruneWalk, zeroSliceP, zeroSliceBits, zeroBit, Option.map_some, he,
          minD_cons_eq_zero, List.mem_cons, or_assoc, or_left_comm, or_comm,
          eq_comm] using h
    · have h := ih held (e.r :: tr)
        (⟨ac.sliceRev, e.r :: ac.ranksAtEmpty,
          e.r :: ac.imgAlphaHat⟩ : PruneWalkResult Q)
      simpa [pruneWalk, zeroSliceP, zeroSliceBits, zeroBit, Option.map_some, he,
        decide_mem_cons_zero, eq_comm, Bool.or_comm] using h

lemma zeroBit_empty_iff [dec : ∀ s : Set Q, Decidable s.Nonempty] (e : PreEntry Q) :
    (¬ e.s.Nonempty ∧ e.r = 0) ↔
      ((zeroBit (Q := Q) e).1 = false ∧ (zeroBit (Q := Q) e).2 = true) := by
  by_cases hne : e.s.Nonempty <;> by_cases hz : e.r = 0 <;>
    simp [zeroBit, hne, hz]

lemma exists_map_zeroBit_congr [dec : ∀ s : Set Q, Decidable s.Nonempty]
    {ps1 ps2 : PreSlice Q} (hbits : ps1.map (zeroBit (Q := Q)) = ps2.map (zeroBit (Q := Q)))
    (P : Bool × Bool → Prop) :
    (∃ e ∈ ps1, P (zeroBit (Q := Q) e)) ↔
      (∃ e ∈ ps2, P (zeroBit (Q := Q) e)) := by
  have h : (∃ b ∈ ps1.map (zeroBit (Q := Q)), P b) ↔
      ∃ b ∈ ps2.map (zeroBit (Q := Q)), P b := by rw [hbits]
  simpa only [List.mem_map, exists_exists_and_eq_and] using h

lemma zeroSliceP_congr [dec : ∀ s : Set Q, Decidable s.Nonempty]
    {ps1 ps2 : PreSlice Q} (hbits : ps1.map (zeroBit (Q := Q)) = ps2.map (zeroBit (Q := Q)))
    {held1 held2 : Option (PreEntry Q)}
    (hheld : held1.map (fun e => decide (e.r = 0))
      = held2.map (fun e => decide (e.r = 0)))
    {tr1 tr2 : List ℕ} (htr : decide (0 ∈ tr1) = decide (0 ∈ tr2)) :
    zeroSliceP ps1 held1 tr1 ↔ zeroSliceP ps2 held2 tr2 := by
  unfold zeroSliceP
  rw [hbits, hheld, htr]

lemma prune_slice_zero_iff [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (ps : PreSlice Q) :
    0 ∈ (prune ps).slice.map (·.r) ↔ zeroSliceP ps none [] := by
  rw [prune_slice, List.map_reverse, List.mem_reverse]
  rw [pruneWalk_slice_zero_iff]
  simp

lemma pruneWalk_imgAlphaHat_zero (ps : PreSlice Q) (held : Option (PreEntry Q))
    (tr : List ℕ) (ac : PruneWalkResult Q) [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    0 ∈ (pruneWalk ps held tr ac).imgAlphaHat ↔
      0 ∈ ac.imgAlphaHat ∨ ∃ e ∈ ps, e.r = 0 := by
  induction ps generalizing held tr ac with
  | nil =>
    cases held with
    | none => simp [pruneWalk]
    | some e => simp [pruneWalk]
  | cons e rest ih =>
    by_cases he : e.s.Nonempty
    · by_cases hz : e.r = 0
      · cases held with
        | none =>
          simpa [pruneWalk, he, hz, eq_comm] using ih (some e) []
            (⟨ac.sliceRev, ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩ : PruneWalkResult Q)
        | some h =>
          simpa [pruneWalk, he, hz, eq_comm] using ih (some e) []
            (⟨⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
              ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩ : PruneWalkResult Q)
      · cases held with
        | none =>
          simpa [pruneWalk, he, hz, eq_comm] using ih (some e) []
            (⟨ac.sliceRev, ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩ : PruneWalkResult Q)
        | some h =>
          simpa [pruneWalk, he, hz, eq_comm] using ih (some e) []
            (⟨⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
              ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩ : PruneWalkResult Q)
    · by_cases hz : e.r = 0
      · simpa [pruneWalk, ite_eq_right he, hz, or_assoc, or_left_comm, or_comm,
          List.mem_cons, eq_comm] using
          ih held (e.r :: tr)
            ⟨ac.sliceRev, e.r :: ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩
      · simpa [pruneWalk, ite_eq_right he, hz, or_assoc, or_left_comm, or_comm,
          List.mem_cons, eq_comm] using
          ih held (e.r :: tr)
            ⟨ac.sliceRev, e.r :: ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩

lemma pruneWalk_ranksAtEmpty_zero (ps : PreSlice Q) (held : Option (PreEntry Q))
    (tr : List ℕ) (ac : PruneWalkResult Q) [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    0 ∈ (pruneWalk ps held tr ac).ranksAtEmpty ↔
      0 ∈ ac.ranksAtEmpty ∨ ∃ e ∈ ps, ¬ e.s.Nonempty ∧ e.r = 0 := by
  induction ps generalizing held tr ac with
  | nil =>
    cases held with
    | none => simp [pruneWalk]
    | some e => simp [pruneWalk]
  | cons e rest ih =>
    by_cases he : e.s.Nonempty
    · cases held with
      | none =>
        simpa [pruneWalk, he] using ih (some e) []
          (⟨ac.sliceRev, ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩ : PruneWalkResult Q)
      | some h =>
        simpa [pruneWalk, he] using ih (some e) []
          (⟨⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
            ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩ : PruneWalkResult Q)
    · let ac' : PruneWalkResult Q :=
        ⟨ac.sliceRev, e.r :: ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩
      simpa [pruneWalk, ite_eq_right he, or_assoc, or_left_comm, or_comm,
        he, List.mem_cons, eq_comm] using
        ih held (e.r :: tr)
          ⟨ac.sliceRev, e.r :: ac.ranksAtEmpty, e.r :: ac.imgAlphaHat⟩

lemma prune_zero_green_congr [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    {ps1 ps2 : PreSlice Q} (hbits : ps1.map (zeroBit (Q := Q)) = ps2.map (zeroBit (Q := Q))) :
    (0 ∈ (prune ps1).green ↔ 0 ∈ (prune ps2).green) := by
  rw [green_iff_in_slice_and_ranksAtEmpty ps1 0,
    green_iff_in_slice_and_ranksAtEmpty ps2 0]
  have hs1 := prune_slice_zero_iff ps1
  have hs2 := prune_slice_zero_iff ps2
  have hsp : zeroSliceP ps1 none [] ↔ zeroSliceP ps2 none [] :=
    zeroSliceP_congr hbits (by simp) (by simp)
  have he1 : 0 ∈ (pruneWalk ps1 none [] ⟨[], [], []⟩).ranksAtEmpty ↔
      ∃ e ∈ ps1, ¬ e.s.Nonempty ∧ e.r = 0 := by
    rw [pruneWalk_ranksAtEmpty_zero]
    simp
  have he2 : 0 ∈ (pruneWalk ps2 none [] ⟨[], [], []⟩).ranksAtEmpty ↔
      ∃ e ∈ ps2, ¬ e.s.Nonempty ∧ e.r = 0 := by
    rw [pruneWalk_ranksAtEmpty_zero]
    simp
  have hex := exists_map_zeroBit_congr hbits (fun b => b.1 = false ∧ b.2 = true)
  have heq : (∃ e ∈ ps1, ¬ e.s.Nonempty ∧ e.r = 0) ↔
      ∃ e ∈ ps2, ¬ e.s.Nonempty ∧ e.r = 0 := by
    simpa only [zeroBit_empty_iff] using hex
  rw [hs1, hs2, he1, he2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hsp.mp h1, heq.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hsp.mpr h1, heq.mpr h2⟩

lemma prune_zero_red_congr [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    {ps1 ps2 : PreSlice Q} (hbits : ps1.map (zeroBit (Q := Q)) = ps2.map (zeroBit (Q := Q))) :
    (0 ∈ (prune ps1).red ↔ 0 ∈ (prune ps2).red) := by
  rw [red_iff ps1 0, red_iff ps2 0]
  have hs1 := prune_slice_zero_iff ps1
  have hs2 := prune_slice_zero_iff ps2
  have hsp : zeroSliceP ps1 none [] ↔ zeroSliceP ps2 none [] :=
    zeroSliceP_congr hbits (by simp) (by simp)
  have hns : (0 ∉ (prune ps1).slice.map (·.r)) ↔
      (0 ∉ (prune ps2).slice.map (·.r)) := by
    rw [hs1, hs2]
    exact not_congr hsp
  have hi1 : 0 ∈ (pruneWalk ps1 none [] ⟨[], [], []⟩).imgAlphaHat ↔
      ∃ e ∈ ps1, e.r = 0 := by
    rw [pruneWalk_imgAlphaHat_zero]
    simp
  have hi2 : 0 ∈ (pruneWalk ps2 none [] ⟨[], [], []⟩).imgAlphaHat ↔
      ∃ e ∈ ps2, e.r = 0 := by
    rw [pruneWalk_imgAlphaHat_zero]
    simp
  have hex := exists_map_zeroBit_congr hbits (fun b => b.2 = true)
  have himg : (∃ e ∈ ps1, e.r = 0) ↔ ∃ e ∈ ps2, e.r = 0 := by
    simpa only [zeroBit, decide_eq_true_eq, Prod.snd] using hex
  rw [hi1, hi2, hns]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨himg.mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨himg.mpr h1, h2⟩

end LeanNbadet.Determinize
