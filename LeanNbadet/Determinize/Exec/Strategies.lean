/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Exec.Core

/-!
# Executable merge strategies

The computable merge strategies (identity, max-collapse, Safra) and the
generic executable `determinizeG` construction live here; the finite-data
mirror and traversal bridges are in `Exec/Core.lean`.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Exec

open Set Cslib Automata

variable {Q : Type*} {Symbol : Type*}

/-! ## The executable max-collapse strategy -/

/-- The forcing predicate for a group boundary between `j` and `j+1`: C1
    (`rank < k` on either side) or C2 (`ps[j]` carries the rank `k`). -/
def bannedAt (ps : ESlice Q) (k j : ℕ) : Bool :=
  if hj : j + 1 < ps.length then
    decide ((ps[j]'(Nat.lt_of_succ_lt hj)).r < k
      ∨ (ps[j + 1]'hj).r < k
      ∨ (ps[j]'(Nat.lt_of_succ_lt hj)).r = k)
  else false

lemma bannedAt_true {ps : ESlice Q} {k j : ℕ} (hj : j + 1 < ps.length) :
    bannedAt ps k j = true ↔
      (ps[j]'(Nat.lt_of_succ_lt hj)).r < k
        ∨ (ps[j + 1]'hj).r < k
        ∨ (ps[j]'(Nat.lt_of_succ_lt hj)).r = k := by
  simp only [bannedAt, dite_eq_left hj, decide_eq_true_iff]

/-- The greedy max-collapse group label: the number of forced boundaries
    strictly before `i` (the coarsest admissible partition). -/
def maxCollapseGrp (ps : ESlice Q) (k : ℕ) (i : Fin ps.length) : ℕ :=
  ((List.range (i : ℕ)).filter (bannedAt ps k)).length

/-- Nat-indexed form of the label. -/
def maxCollapseGrpNat (ps : ESlice Q) (k n : ℕ) : ℕ :=
  ((List.range n).filter (bannedAt ps k)).length

lemma maxCollapseGrpNat_succ (n : ℕ) :
    maxCollapseGrpNat ps k (n + 1)
      = maxCollapseGrpNat ps k n + (if bannedAt ps k n then 1 else 0) := by
  simp only [maxCollapseGrpNat]
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases hb : bannedAt ps k n <;> simp [hb]

lemma maxCollapseGrpNat_le_succ (n : ℕ) :
    maxCollapseGrpNat ps k n ≤ maxCollapseGrpNat ps k (n + 1) := by
  rw [maxCollapseGrpNat_succ]
  split <;> omega

lemma maxCollapseGrpNat_mono {n m : ℕ} (h : n ≤ m) :
    maxCollapseGrpNat ps k n ≤ maxCollapseGrpNat ps k m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (maxCollapseGrpNat_le_succ _)

private lemma maxCollapseGrp_succ_of_banned {ps : ESlice Q} {k : ℕ} (l : Fin ps.length)
    (hj : (l : ℕ) + 1 < ps.length) (hb : bannedAt ps k (l : ℕ) = true) :
    maxCollapseGrp ps k ⟨(l : ℕ) + 1, hj⟩ = maxCollapseGrp ps k l + 1 := by
  have hs := maxCollapseGrpNat_succ (ps := ps) (k := k) (l : ℕ)
  rw [show maxCollapseGrp ps k l = maxCollapseGrpNat ps k l from rfl,
    show maxCollapseGrp ps k ⟨(l : ℕ) + 1, hj⟩ = maxCollapseGrpNat ps k ((l : ℕ) + 1) from rfl,
    hs, hb]
  simp

/-- The executable max-collapse spec. -/
def maxCollapseEMergeSpec (ps : ESlice Q) (k : ℕ) (hne : 0 < ps.length) : EMergeSpec ps k where
  ps_ne := hne
  grp := maxCollapseGrp ps k
  mono := fun i j hij => maxCollapseGrpNat_mono hij
  start0 := by simp [maxCollapseGrp]
  noSkip := fun i h => by
    have hs : maxCollapseGrp ps k ⟨(i : ℕ) + 1, h⟩
        = maxCollapseGrp ps k i + (if bannedAt ps k (i : ℕ) then 1 else 0) := by
      rw [show maxCollapseGrp ps k ⟨(i : ℕ) + 1, h⟩
          = maxCollapseGrpNat ps k ((i : ℕ) + 1) from rfl,
        show maxCollapseGrp ps k i = maxCollapseGrpNat ps k (i : ℕ) from rfl,
        maxCollapseGrpNat_succ]
    rw [hs]
    split <;> omega
  lt_k_single := fun l hl i hi => by
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · -- i < l: the boundary at l-1 is forced
      have hlpos : 0 < (l : ℕ) := by omega
      have hj : (l : ℕ) - 1 + 1 < ps.length := by omega
      have hb : bannedAt ps k ((l : ℕ) - 1) = true := by
        rw [bannedAt_true hj]
        right; left
        have hidx : ((l : ℕ) - 1) + 1 = (l : ℕ) := by omega
        have hentry : (ps.get ⟨((l : ℕ) - 1) + 1, hj⟩ : EEntry Q).r = (ps.get l).r := by
          have hfin : (⟨((l : ℕ) - 1) + 1, hj⟩ : Fin ps.length) = l := Fin.ext hidx
          rw [hfin]
        change (ps.get ⟨((l : ℕ) - 1) + 1, hj⟩ : EEntry Q).r < k
        rw [hentry]
        exact hl
      have hsucc : maxCollapseGrp ps k l
          = maxCollapseGrp ps k ⟨(l : ℕ) - 1, Nat.lt_of_succ_lt hj⟩ + 1 := by
        have hs := maxCollapseGrpNat_succ (ps := ps) (k := k) ((l : ℕ) - 1)
        rw [show maxCollapseGrp ps k ⟨(l : ℕ) - 1, Nat.lt_of_succ_lt hj⟩
            = maxCollapseGrpNat ps k ((l : ℕ) - 1) from rfl,
          show maxCollapseGrp ps k l = maxCollapseGrpNat ps k (l : ℕ) from rfl,
          show (l : ℕ) = (l : ℕ) - 1 + 1 from by omega,
          hs, hb]
        simp
      have hle : maxCollapseGrp ps k i ≤ maxCollapseGrp ps k ⟨(l : ℕ) - 1, Nat.lt_of_succ_lt hj⟩ :=
        maxCollapseGrpNat_mono (n := (i : ℕ)) (m := (l : ℕ) - 1) (by omega)
      omega
    · -- i > l: the boundary at l is forced
      have hj : (l : ℕ) + 1 < ps.length := by omega
      have hb : bannedAt ps k (l : ℕ) = true := by
        rw [bannedAt_true hj]
        left
        exact hl
      have hsucc := maxCollapseGrp_succ_of_banned l hj hb
      have hle : maxCollapseGrp ps k ⟨(l : ℕ) + 1, hj⟩ ≤ maxCollapseGrp ps k i :=
        maxCollapseGrpNat_mono (n := (l : ℕ) + 1) (m := (i : ℕ)) (by omega)
      omega
  eq_k_right := fun l hl i hi => by
    have hj : (l : ℕ) + 1 < ps.length := by omega
    have hb : bannedAt ps k (l : ℕ) = true := by
      rw [bannedAt_true hj]
      right; right
      exact hl
    have hsucc := maxCollapseGrp_succ_of_banned l hj hb
    have hle : maxCollapseGrp ps k ⟨(l : ℕ) + 1, hj⟩ ≤ maxCollapseGrp ps k i :=
      maxCollapseGrpNat_mono (n := (l : ℕ) + 1) (m := (i : ℕ)) (by omega)
    omega

/-! ## The executable max-collapse is the abstract max-collapse

The abstract `maxCollapseSpec` groups by the greedy `groupEnd`; the executable
`maxCollapseEMergeSpec` counts forced boundaries `bannedAt`.  The bridge is
the forced-boundary predicate `maxBanned` (defined next to `maxCollapseSpec`):
`bannedAt ps k j = maxBanned (ps.map toPre) k j`, so the executable label is
the abstract count (`maxCollapseGrp_eq_count`). -/

/-- The executable forced-boundary predicate is the abstract one on the
    coerced slice. -/
lemma bannedAt_eq_maxBanned (ps : ESlice Q) (k j : ℕ) :
    bannedAt ps k j = maxBanned (ps.map toPre) k j := by
  by_cases hj : j + 1 < ps.length
  · have hj' : j + 1 < (ps.map toPre).length := by simpa using hj
    apply Bool.eq_iff_iff.mpr
    rw [bannedAt_true hj, maxBanned_true hj']
    simp only [List.getElem_map, toPre]
  · have hj' : ¬ j + 1 < (ps.map toPre).length := by simpa using hj
    simp only [bannedAt, maxBanned, dite_eq_right hj, dite_eq_right hj']

/-- The executable group label is the abstract count of forced boundaries. -/
lemma maxCollapseGrp_eq_count (ps : ESlice Q) (k : ℕ) (i : Fin ps.length) :
    maxCollapseGrp ps k i
      = ((List.range (i : ℕ)).filter (maxBanned (ps.map toPre) k)).length := by
  simp only [maxCollapseGrp]
  have hfun : bannedAt ps k = maxBanned (ps.map toPre) k :=
    funext (bannedAt_eq_maxBanned ps k)
  rw [hfun]

/-! ## The executable merge strategy interface -/

/-- An executable merge strategy: a total choice of `EMergeSpec`. -/
structure EMergeStrategy (Q : Type*) where
  /-- Choose a merge spec for a nonempty finite slice. -/
  choose : (ps : ESlice Q) → (k : ℕ) → (G : List ℕ) → 0 < ps.length → EMergeSpec ps k

/-- The identity (Muller–Schupp) executable strategy. -/
def identityEMergeStrategy : EMergeStrategy Q where
  choose ps k _G hne :=
    { ps_ne := hne
    , grp := fun i => (i : ℕ)
    , mono := fun i j hij => hij
    , start0 := rfl
    , noSkip := fun i h => by simp
    , lt_k_single := fun l hl i hi => hi
    , eq_k_right := fun l hl i hi => by simp only [ne_eq]; omega }

/-- The max-collapse executable strategy (the coarsest admissible grouping). -/
def maxCollapseEMergeStrategy : EMergeStrategy Q where
  choose ps k _G hne := maxCollapseEMergeSpec ps k hne

/-- The identity executable spec is the abstract identity spec. -/
lemma identityEMergeSpec_toMergeSpec (ps : ESlice Q) (k : ℕ) {G : List ℕ} (hne : 0 < ps.length) :
    (identityEMergeStrategy.choose ps k G hne).toMergeSpec
      = identityMergeSpec (ps.map toPre) k (by simpa using hne) := rfl

/-- Executable Safra subtree start (mirror of `safraStart`). -/
def safraStartE (ps : ESlice Q) (l : Fin ps.length) : ℕ :=
  let js : List ℕ :=
    (((List.range (l : ℕ)).attach).filter
      (fun j => (ps.get ⟨j.1, Nat.lt_trans (List.mem_range.mp j.2) l.isLt⟩).r
        ≤ (ps.get l).r)).map (·.1)
  if js = [] then 0 else js.foldr max 0 + 1

/-- Executable green predicate. -/
def safraGreenE (k : ℕ) (G : List ℕ) (r : ℕ) : Prop := r ∈ G ∧ k ≤ r

/-- Executable Safra cut predicate. -/
def safraCutE (ps : ESlice Q) (k : ℕ) (G : List ℕ) (b : ℕ) : Prop :=
  ¬ ∃ l : Fin ps.length, safraGreenE k G (ps.get l).r
    ∧ safraStartE ps l ≤ b - 1 ∧ b ≤ (l : ℕ)

/-- Boolean decision of `safraCutE` (computable). -/
def safraCutEB (ps : ESlice Q) (k : ℕ) (G : List ℕ) (b : ℕ) : Bool :=
  !(List.any (List.finRange ps.length) (fun l =>
      G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ)))

/-- The rank projection commutes with mapping `toPre` (Nat index). -/
lemma map_toPre_getElem (ps : ESlice Q) (i : Fin ps.length)
    (h : i.1 < (ps.map toPre).length) :
    ((ps.map toPre)[i.1]'h).r = (ps.get i).r := by
  simp only [List.getElem_map, List.get_eq_getElem, toPre]

/-- The rank projection commutes with mapping `toPre` (Fin index). -/
lemma map_toPre_get (ps : ESlice Q) (i : Fin ps.length)
    (h : i.1 < (ps.map toPre).length) :
    ((ps.map toPre)[(⟨i.1, h⟩ : Fin (ps.map toPre).length)]).r = (ps.get i).r := by
  change ((ps.map toPre).get ⟨i.1, h⟩).r = (ps.get i).r
  simp only [List.get_eq_getElem, List.getElem_map, toPre]

/-- The executable start agrees with the abstract start on represented slices. -/
lemma safraStartE_eq (ps : ESlice Q) (l : Fin ps.length)
    (l' : Fin (ps.map toPre).length) (hl : (l' : ℕ) = (l : ℕ)) :
    safraStartE ps l = safraStart (ps.map toPre) l' := by
  have hl' : l' = ⟨(l : ℕ), by rw [List.length_map]; exact l.isLt⟩ := Fin.ext hl
  subst hl'
  have hjs : (((List.range (l : ℕ)).attach).filter
        (fun j => (ps.get ⟨j.1, Nat.lt_trans (List.mem_range.mp j.2) l.isLt⟩).r
          ≤ (ps.get l).r)).map (·.1)
      = (((List.range (l : ℕ)).attach).filter
        (fun j => ((ps.map toPre)[j.1]'(by
            have h := List.mem_range.mp j.2
            rw [List.length_map]
            omega)).r
          ≤ ((ps.map toPre)[(⟨(l : ℕ), by rw [List.length_map]; exact l.isLt⟩ :
              Fin (ps.map toPre).length)]).r)).map
          (·.1) := by
    apply congrArg (List.map Subtype.val)
    apply List.filter_congr
    intro j hj
    rw [decide_eq_decide]
    constructor
    · intro h
      rw [map_toPre_getElem ps ⟨j.1, Nat.lt_trans (List.mem_range.mp j.2) l.isLt⟩
          (by have h' := List.mem_range.mp j.2; rw [List.length_map]; omega),
        map_toPre_get ps l (by rw [List.length_map]; exact l.isLt)]
      exact h
    · intro h
      rw [← map_toPre_getElem ps ⟨j.1, Nat.lt_trans (List.mem_range.mp j.2) l.isLt⟩
          (by have h' := List.mem_range.mp j.2; rw [List.length_map]; omega),
        ← map_toPre_get ps l (by rw [List.length_map]; exact l.isLt)]
      exact h
  dsimp only [safraStartE, safraStart]
  rw [hjs]

/-- The executable cut predicate agrees with the abstract cut. -/
lemma safraCutE_iff (ps : ESlice Q) (k : ℕ) (G : List ℕ) (b : ℕ) :
    safraCutE ps k G b ↔ safraCut (ps.map toPre) k {n : ℕ | n ∈ G} b := by
  unfold safraCutE safraCut safraGreenE safraGreen
  constructor
  · rintro h ⟨lA, hgA, hsA, hbA⟩
    apply h
    refine ⟨⟨lA.1, lt_of_lt_of_eq lA.2 (List.length_map (f := toPre))⟩,
      ?_, ?_, ?_⟩
    · rw [map_toPre_get ps ⟨lA.1, lt_of_lt_of_eq lA.2 (List.length_map (f := toPre))⟩
        (by simpa using lA.2)] at hgA
      simpa only [Set.mem_ofPred_eq] using hgA
    · rw [safraStartE_eq ps _ lA rfl]
      exact hsA
    · exact hbA
  · rintro h ⟨l, hg, hs, hb⟩
    apply h
    refine ⟨⟨l.1, by rw [List.length_map]; exact l.2⟩, ?_, ?_, ?_⟩
    · rw [← map_toPre_get ps l (by rw [List.length_map]; exact l.2)] at hg
      simpa only [Set.mem_ofPred_eq] using hg
    · rw [← safraStartE_eq ps l ⟨l.1, by rw [List.length_map]; exact l.2⟩ rfl]
      exact hs
    · exact hb

/-- Boolean cut decision reflects the executable cut predicate. -/
lemma safraCutEB_eq_true_iff (ps : ESlice Q) (k : ℕ) (G : List ℕ) (b : ℕ) :
    safraCutEB ps k G b = true ↔ safraCutE ps k G b := by
  have hanyP : List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ)) = true
      ↔ ∃ l : Fin ps.length, safraGreenE k G (ps.get l).r
          ∧ safraStartE ps l ≤ b - 1 ∧ b ≤ (l : ℕ) := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, -, hp⟩
      simp only [Bool.and_eq_true, List.contains_iff_mem, Nat.ble_eq] at hp
      exact ⟨x, ⟨⟨hp.1.1.1, hp.1.1.2⟩, hp.1.2, hp.2⟩⟩
    · rintro ⟨x, hg, hs, hb⟩
      refine ⟨x, List.mem_finRange x, ?_⟩
      simp only [Bool.and_eq_true, List.contains_iff_mem, Nat.ble_eq]
      exact ⟨⟨⟨hg.1, hg.2⟩, hs⟩, hb⟩
  have hb : (Bool.not (List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ))) = true)
      ↔ ¬ (List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ)) = true) := by
    cases List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ)) <;> simp
  unfold safraCutE
  rw [show safraCutEB ps k G b = Bool.not (List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ))) from rfl,
    hb, hanyP]

/-- The executable Safra group-label recursion: `grp i = #{cut boundaries ≤ i}`. -/
def safraGrpFunE (ps : ESlice Q) (k : ℕ) (G : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => safraGrpFunE ps k G n + (if safraCutEB ps k G (n + 1) then 1 else 0)

@[simp] lemma safraGrpFunE_zero (ps : ESlice Q) (k : ℕ) (G : List ℕ) :
    safraGrpFunE ps k G 0 = 0 := rfl

@[simp] lemma safraGrpFunE_succ (ps : ESlice Q) (k : ℕ) (G : List ℕ) (n : ℕ) :
    safraGrpFunE ps k G (n + 1)
      = safraGrpFunE ps k G n + (if safraCutEB ps k G (n + 1) then 1 else 0) := rfl

/-- The executable Safra group label. -/
def safraGrpE (ps : ESlice Q) (k : ℕ) (G : List ℕ) (i : Fin ps.length) : ℕ :=
  safraGrpFunE ps k G (i : ℕ)

/-- The executable group-label recursion computes the abstract one. -/
lemma safraGrpFunE_eq (ps : ESlice Q) (k : ℕ) (G : List ℕ) (n : ℕ) :
    safraGrpFunE ps k G n = safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [safraGrpFunE_succ, safraGrpFun_succ, ih]
    congr 1
    by_cases h : safraCut (ps.map toPre) k {m : ℕ | m ∈ G} (n + 1)
    · have hE : safraCutE ps k G (n + 1) := (safraCutE_iff ps k G (n + 1)).mpr h
      rw [ite_eq_left ((safraCutEB_eq_true_iff ps k G (n + 1)).mpr hE), ite_eq_left h]
    · have hE : ¬ safraCutE ps k G (n + 1) :=
        fun hc => h ((safraCutE_iff ps k G (n + 1)).mp hc)
      rw [ite_eq_right (fun hc => hE ((safraCutEB_eq_true_iff ps k G (n + 1)).mp hc)),
        ite_eq_right h]

/-- The Safra emulation merge spec (executable). -/
def safraEMergeSpec (ps : ESlice Q) (k : ℕ) (G : List ℕ)
    (hne : 0 < ps.length) : EMergeSpec ps k where
  ps_ne := hne
  grp := safraGrpE ps k G
  mono := fun i j hij => by
    change safraGrpFunE ps k G (i : ℕ) ≤ safraGrpFunE ps k G (j : ℕ)
    rw [safraGrpFunE_eq, safraGrpFunE_eq]
    exact safraGrpFun_mono (ps.map toPre) k {m : ℕ | m ∈ G} (i : ℕ) (j : ℕ) hij
  start0 := rfl
  noSkip := fun i h => by
    change safraGrpFunE ps k G ((i : ℕ) + 1) ≤ safraGrpFunE ps k G (i : ℕ) + 1
    rw [safraGrpFunE_succ]
    split <;> omega
  lt_k_single := fun l hlk i hig => by
    by_cases hil : (i : ℕ) = (l : ℕ)
    · exact hil
    rcases Nat.lt_or_ge (i : ℕ) (l : ℕ) with hlt | hge
    · have higA : safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (i : ℕ)
          = safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (l : ℕ) := by
        rw [← safraGrpFunE_eq, ← safraGrpFunE_eq]
        exact hig
      have hnc : ¬ safraCut (ps.map toPre) k {m : ℕ | m ∈ G} (l : ℕ) :=
        safraGrpFun_no_cut (ps := ps.map toPre) (k := k) (G := {m : ℕ | m ∈ G})
          (b := (i : ℕ)) (l : ℕ) (by omega) higA (l : ℕ) (by omega) (by omega)
      have hkr := k_le_rank_of_not_cut_self (ps := ps.map toPre) (k := k)
        (G := {m : ℕ | m ∈ G}) (b := (l : ℕ)) (by rw [List.length_map]; exact l.isLt) hnc
      rw [map_toPre_getElem ps l (by rw [List.length_map]; exact l.isLt)] at hkr
      have hlk' : (ps.get l).r < k := hlk
      omega
    · have higA : safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (l : ℕ)
          = safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (i : ℕ) := by
        rw [← safraGrpFunE_eq, ← safraGrpFunE_eq]
        exact hig.symm
      have hnc : ¬ safraCut (ps.map toPre) k {m : ℕ | m ∈ G} ((l : ℕ) + 1) :=
        safraGrpFun_no_cut (ps := ps.map toPre) (k := k) (G := {m : ℕ | m ∈ G})
          (b := (l : ℕ)) (i : ℕ) (by omega) higA ((l : ℕ) + 1) (by omega) (by omega)
      have hkr := k_lt_rank_of_not_cut_succ (ps := ps.map toPre) (k := k)
        (G := {m : ℕ | m ∈ G}) (b := (l : ℕ)) (by rw [List.length_map]; exact l.isLt) hnc
      rw [map_toPre_getElem ps l (by rw [List.length_map]; exact l.isLt)] at hkr
      have hlk' : (ps.get l).r < k := hlk
      omega
  eq_k_right := fun l hlk i hli hig => by
    have higA : safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (l : ℕ)
        = safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (i : ℕ) := by
      rw [← safraGrpFunE_eq, ← safraGrpFunE_eq]
      exact hig.symm
    have hnc : ¬ safraCut (ps.map toPre) k {m : ℕ | m ∈ G} ((l : ℕ) + 1) :=
      safraGrpFun_no_cut (ps := ps.map toPre) (k := k) (G := {m : ℕ | m ∈ G})
        (b := (l : ℕ)) (i : ℕ) (by omega) higA ((l : ℕ) + 1) (by omega) (by omega)
    have hkr := k_lt_rank_of_not_cut_succ (ps := ps.map toPre) (k := k)
      (G := {m : ℕ | m ∈ G}) (b := (l : ℕ)) (by rw [List.length_map]; exact l.isLt) hnc
    rw [map_toPre_getElem ps l (by rw [List.length_map]; exact l.isLt)] at hkr
    have hlk' : (ps.get l).r = k := hlk
    omega

/-- The executable Safra strategy. -/
def safraEMergeStrategy (Q : Type*) : EMergeStrategy Q where
  choose ps k G hne := safraEMergeSpec ps k G hne


/-! ## The generic automaton `determinizeG` -/

/-- Merge with a strategy on a possibly-empty slice (the empty case needs no
    spec and merges to the empty slice). -/
def mergeSliceGEOpt [DecidableEq Q] (ps : ESlice Q) (k : ℕ) (G : List ℕ) (σs : EMergeStrategy Q) :
    ESlice Q :=
  if h : 0 < ps.length then mergeSliceGE ps (σs.choose ps k G h) else []

/-- One generic slice-to-slice executable transition (with the strategy). -/
def nextSliceGE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (σs : EMergeStrategy Q) (ps : ESlice Q)
    (h : ∀ i : Fin ps.length, (ps.get i).r < ps.length) (x : Symbol) :
    { ps' : ESlice Q // ∀ i : Fin ps'.length, (ps'.get i).r < ps'.length } × ℕ :=
  let pr := pruneE (stepE δ F (componentOfE ps h) x)
  ⟨⟨normalizeE (mergeSliceGEOpt pr.slice pr.domRank pr.green σs),
    normalizeE_rank_lt_length_fin _⟩, pr.priority⟩

/-- The generic executable transition function. -/
def dtrG [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (c : DState Q) (x : Symbol) : DState Q :=
  (nextSliceGE δ F σs c.1 c.2 x).1

/-- The generic executable priority function. -/
def dprioG [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (c : DState Q) (x : Symbol) : ℕ :=
  (nextSliceGE δ F σs c.1 c.2 x).2

/-- **`determinizeG`: the executable DPA built from an NBA and an executable
    merge strategy** (det:1092–1255; generalizing `determinizeE`, which is the
    identity strategy). -/
def determinizeG [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q)
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length) :
    DPA (DState Q) Symbol where
  tr c x := dtrG (succImage nba) (acceptE nba) σs c x
  start := ⟨startSlice, hstart⟩
  prio c x := dprioG (succImage nba) (acceptE nba) σs c x


/-! ### The identity strategy is the executable identity pipeline

`determinizeG` at `identityEMergeStrategy` is `determinizeE` pointwise, so the
identity packaging theorems (`Packaging.lean`) are specializations of the
generic ones instead of parallel proofs.  The identity merge is
definitionally `ps`; `mergeSliceGE_identity` bridges its grouped form to it. -/

lemma toPre_inj : Function.Injective (toPre : EEntry Q → PreEntry Q) := by
  intro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h
  simp only [toPre, PreEntry.mk.injEq] at h
  obtain ⟨hs, hr⟩ := h
  rw [Finset.coe_injective hs, hr]

lemma mergeSliceGE_identity [DecidableEq Q] (ps : ESlice Q) (k : ℕ) (G : List ℕ)
    (hne : 0 < ps.length) :
    mergeSliceGE ps (identityEMergeStrategy.choose ps k G hne) = ps := by
  rw [← List.map_inj_right toPre_inj]
  rw [mergeSlice_bridge_gen, identityEMergeSpec_toMergeSpec, mergeSlice_identity]

lemma mergeSliceGEOpt_identity [DecidableEq Q] (ps : ESlice Q) (k : ℕ) (G : List ℕ) :
    mergeSliceGEOpt ps k G identityEMergeStrategy = ps := by
  unfold mergeSliceGEOpt
  split
  · rename_i hne
    exact mergeSliceGE_identity ps k G hne
  · rename_i hne
    have h0 : ps = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    rw [h0]

lemma nextSliceGE_identity [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (ps : ESlice Q)
    (h : ∀ i : Fin ps.length, (ps.get i).r < ps.length) (x : Symbol) :
    nextSliceGE δ F identityEMergeStrategy ps h x = nextSliceE δ F ps h x := by
  unfold nextSliceGE nextSliceE
  dsimp only
  apply Prod.ext
  · apply Subtype.ext
    dsimp only
    rw [mergeSliceGEOpt_identity, mergeSliceE]
  · rfl

lemma dtrG_identity [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (c : DState Q) (x : Symbol) :
    dtrG δ F identityEMergeStrategy c x = dtr δ F c x := by
  unfold dtrG dtr
  rw [nextSliceGE_identity]

lemma dprioG_identity [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (c : DState Q) (x : Symbol) :
    dprioG δ F identityEMergeStrategy c x = dprio δ F c x := by
  unfold dprioG dprio
  rw [nextSliceGE_identity]

lemma determinizeG_identity [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length) :
    determinizeG nba identityEMergeStrategy startSlice hstart
      = determinizeE nba startSlice hstart := by
  unfold determinizeG determinizeE
  have ht : (fun c x => dtrG (succImage nba) (acceptE nba) identityEMergeStrategy c x)
      = (fun c x => dtr (succImage nba) (acceptE nba) c x) := by
    funext c x
    exact dtrG_identity (succImage nba) (acceptE nba) c x
  have hp : (fun c x => dprioG (succImage nba) (acceptE nba) identityEMergeStrategy c x)
      = (fun c x => dprio (succImage nba) (acceptE nba) c x) := by
    funext c x
    exact dprioG_identity (succImage nba) (acceptE nba) c x
  rw [ht, hp]

/-- **The generic transition spec:** the executable `determinizeG` transition
    computes the general pipeline `step → prune → merge (σE) → normalize`,
    with the abstract priority, where `σE` is the strategy's choice at the
    executable pruned slice (nonemptiness supplied by the caller). -/
theorem determinizeG_spec [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q)
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length)
    (c : DState Q)
    (dec : ∀ s : Set Q, Decidable s.Nonempty)
    {nAbs : ℕ} (cAbs : Component Q nAbs)
    (hpool : nAbs = c.1.length)
    (hc : ComponentCorr cAbs (componentOfE c.1 c.2)) (x : Symbol)
    (hposE : 0 < (pruneE (stepE (succImage nba) (acceptE nba)
      (componentOfE c.1 c.2) x)).slice.length) :
    (determinizeG nba σs startSlice hstart).prio c x
        = (prune (step nba cAbs x) (dec := dec)).priority ∧
      ((determinizeG nba σs startSlice hstart).tr c x).1.map toPre
        = normalize (mergeSlice ((pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).slice.map toPre)
            (σs.choose (pruneE (stepE (succImage nba) (acceptE nba)
                (componentOfE c.1 c.2) x)).slice
              (pruneE (stepE (succImage nba) (acceptE nba)
                (componentOfE c.1 c.2) x)).domRank (pruneE (stepE (succImage nba) (acceptE nba)
                (componentOfE c.1 c.2) x)).green hposE).toMergeSpec) := by
  have ht := transition_bridge_gen (succImage nba)
    (fun q x q' => mem_succImage nba q x q') (acceptE nba) (coe_acceptE nba)
    cAbs (componentOfE c.1 c.2) hc hpool x dec
    (σs.choose (pruneE (stepE (succImage nba) (acceptE nba)
      (componentOfE c.1 c.2) x)).slice
      (pruneE (stepE (succImage nba) (acceptE nba)
        (componentOfE c.1 c.2) x)).domRank (pruneE (stepE (succImage nba) (acceptE nba)
        (componentOfE c.1 c.2) x)).green hposE)
  constructor
  · change (nextSliceGE (succImage nba) (acceptE nba) σs c.1 c.2 x).2
      = (prune (step nba cAbs x) (dec := dec)).priority
    rw [nextSliceGE]
    dsimp only
    exact ht.2
  · change ((nextSliceGE (succImage nba) (acceptE nba) σs c.1 c.2 x).1.1.map toPre)
      = normalize (mergeSlice ((pruneE (stepE (succImage nba) (acceptE nba)
            (componentOfE c.1 c.2) x)).slice.map toPre)
          (σs.choose (pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).slice
            (pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).domRank
            (pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).green hposE).toMergeSpec)
    rw [nextSliceGE]
    dsimp only
    simp only [mergeSliceGEOpt, dite_eq_left hposE]
    exact ht.1

/-! ### The executable Safra strategy on the worked example

The example's pruned slice is `[({2},6),({1},2),({3},1),({5},5),({4},3),({0},0)]`
with green `{1,5}` and dominating rank `1`.  The green ranks span one subtree
over the first three positions, so they form one group and the rest are
singletons. -/

/-- The Safra group labels on the example: one group of three, then
    singletons. -/
theorem ex_safra_grp :
    (List.finRange (pruneE (stepE exδ exF exInit ())).slice.length).map
        (fun i => safraGrpE (pruneE (stepE exδ exF exInit ())).slice
          (pruneE (stepE exδ exF exInit ())).domRank
          (pruneE (stepE exδ exF exInit ())).green i) = [0, 0, 0, 1, 2, 3] := by
  decide

/-- The Safra merge of the example: the first three positions merge into
    one group, the rest stay singletons. -/
theorem ex_safra_merge :
    (mergeSliceGE (pruneE (stepE exδ exF exInit ())).slice
        (safraEMergeSpec (pruneE (stepE exδ exF exInit ())).slice
          (pruneE (stepE exδ exF exInit ())).domRank
          (pruneE (stepE exδ exF exInit ())).green (by decide))).map
        (fun e => (e.s, e.r))
      = [({2, 1, 3}, 1), ({5}, 5), ({4}, 3), ({0}, 0)] := by
  decide

end LeanNbadet.Determinize.Exec
