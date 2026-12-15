/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Prune.Preservation

/-!
# Merge and survivor helpers

## Contents
- Merged-rank floors (`mergedEntry_ge_of_members_ge`, `normalize_dense_le_of_le`,
  `merged_normalize_rank_ge_k(_of_group_ge)`).
- The `SlotMap` bundle and `idSlotMap`.
- RC-survivor positions (`rc_survives_position_exact`, `rc_survives_position`)
  and survivor slot/count identifications (`prune_slice_slot_eq_filter_count`,
  `prune_slice_slot_eq_of_shared_mem`).
- Pairwise disjointness and set-injectivity of pruned slices.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

section classical

attribute [local instance] Classical.propDecidable

/-- **The merged-value bound by the member ranks (M4.4c δ-phase M1, the
    strategy-free core):** if every member of group `j'` has rank `≥ B`, then
    the merged value (the sInf of the member ranks) is `≥ B`. -/
lemma mergedEntry_ge_of_members_ge {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j' : Fin (σ.grpMax + 1)) (B : ℕ)
    (h : ∀ i : Fin ps.length, σ.grp i = (j' : ℕ) → B ≤ (ps[i]'i.isLt).r) :
    B ≤ (mergedEntry ps σ j').r := by
  unfold mergedEntry
  have hmem : ∀ x ∈ {x | ∃ i : Fin ps.length, σ.grp i = (j' : ℕ) ∧
      (ps[i]'i.isLt).r = x}, B ≤ x := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [← hx]; exact h i hi
  have hne : {x | ∃ i : Fin ps.length, σ.grp i = (j' : ℕ) ∧
      (ps[i]'i.isLt).r = x}.Nonempty := by
    obtain ⟨i, hi⟩ := MergeSpec.grp_surj σ (j' : ℕ) (Nat.lt_succ_iff.mp j'.isLt)
    exact ⟨(ps[i]'i.isLt).r, i, hi, rfl⟩
  exact le_csInf hne hmem

/-- **The slot map (M4.4c δ-phase, the thesis's position-shift abstraction):**
    a map from pruned positions to component slots that never goes backwards
    and never skips a `< k` entry — everything the seam proofs consume about
    the identity count (ω = id) and the merge slot map (ω = grp). -/
structure SlotMap (ps : PreSlice Q) (k : ℕ) where
  /-- the map itself -/
  ω : ℕ → ℕ
  /-- monotone: never goes backwards -/
  mono : ∀ a b : ℕ, a ≤ b → ω a ≤ ω b
  /-- no-skip: a `< k` entry's slot is not passed over by a later position's
      slot -/
  noskip : ∀ (b : Fin ps.length) (c : ℕ), (b : ℕ) < c → c < ps.length →
    ((ps[b]'b.isLt).r < k) → ω b < ω c
  /-- right-anchored strictness: no earlier slot reaches a `< k` entry's slot
      (monotone + the C1 singleton at the `< k` entry) -/
  noskip_at : ∀ (b : Fin ps.length) (c : Fin ps.length), (b : ℕ) < (c : ℕ) →
    ((ps[c]'c.isLt).r < k) → ω b < ω c

/-- **The merge slot map IS a slot map (M4.4c δ-phase, the σ instantiation):**
    `grp` is monotone (`MergeSpec.mono`) and never skips a `< k` entry — the
    entry sits in its C1 singleton group, so any later position's group label
    is strictly larger.  The map is totalized by saturating at `grpMax` for
    out-of-range arguments (never consumed — the seam proofs only apply `ω`
    to in-range positions). -/
noncomputable def mergeSlotMapω {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (a : ℕ) : ℕ :=
  if h : a < ps.length then σ.grp ⟨a, h⟩ else σ.grpMax

/-- The slot of each pruned position after the merge: `mergeSlotMapω` bundled
    with its monotonicity (a `SlotMap`). -/
noncomputable def mergeSlotMap {ps : PreSlice Q} {k K : ℕ} (σ : MergeSpec ps K)
    (hle : k ≤ K) : SlotMap ps k where
  ω := mergeSlotMapω σ
  mono := by
    intro a b hab
    unfold mergeSlotMapω
    by_cases hA : a < ps.length
    · by_cases hB : b < ps.length
      · have hAB : a < ps.length := Nat.lt_of_le_of_lt hab hB
        rw [dite_eq_left hA, dite_eq_left hB]
        exact σ.mono ⟨a, hA⟩ ⟨b, hB⟩ hab
      · rw [dite_eq_left hA, dite_eq_right hB]
        have hle := σ.grp_le_grpMax ⟨a, hA⟩
        omega
    · by_cases hB : b < ps.length
      · rw [dite_eq_right hA, dite_eq_left hB]
        omega
      · rw [dite_eq_right hA, dite_eq_right hB]
  noskip := by
    intro b c hbc hcl hlt
    unfold mergeSlotMapω
    have hB : (b : ℕ) < ps.length := b.isLt
    have hC : (c : ℕ) < ps.length := hcl
    rw [dite_eq_left hB, dite_eq_left hC]
    have hlt' : (ps[b]'b.isLt).r < k := hlt
    -- b's group is a singleton: any position with the same label is b itself
    have hsingle : ∀ i : Fin ps.length, σ.grp i = σ.grp b → (i : ℕ) = (b : ℕ) :=
      σ.lt_k_single b (Nat.lt_of_lt_of_le hlt' hle)
    by_contra hge
    have hle : σ.grp ⟨c, hC⟩ ≤ σ.grp b := Nat.not_lt.mp hge
    have hmono : σ.grp b ≤ σ.grp ⟨c, hC⟩ := by
      have hbc' : (b : ℕ) ≤ ((⟨c, hC⟩ : Fin ps.length) : ℕ) :=
        Nat.le_of_lt hbc
      exact σ.mono b ⟨c, hC⟩ hbc'
    have heq : σ.grp ⟨c, hC⟩ = σ.grp b := Nat.le_antisymm hle hmono
    have hcb : (⟨c, hC⟩ : Fin ps.length) = b := Fin.ext (hsingle ⟨c, hC⟩ heq)
    have : (c : ℕ) = (b : ℕ) := congrArg Fin.val hcb
    omega
  noskip_at := by
    intro b c hbc hlt
    unfold mergeSlotMapω
    rw [dite_eq_left b.isLt, dite_eq_left c.isLt]
    have hmonoL : σ.grp ⟨(b : ℕ), b.isLt⟩ ≤ σ.grp ⟨(c : ℕ), c.isLt⟩ :=
      σ.mono ⟨(b : ℕ), b.isLt⟩ ⟨(c : ℕ), c.isLt⟩ (Nat.le_of_lt hbc)
    by_contra hge
    have heq : σ.grp ⟨(b : ℕ), b.isLt⟩ = σ.grp ⟨(c : ℕ), c.isLt⟩ :=
      Nat.le_antisymm hmonoL (Nat.not_lt.mp hge)
    have hEq : (↑b : ℕ) = (↑c : ℕ) :=
      σ.lt_k_single ⟨(c : ℕ), c.isLt⟩ (Nat.lt_of_lt_of_le hlt hle)
        ⟨(b : ℕ), b.isLt⟩ heq
    omega

lemma prune_slice_pairwise_disjoint (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hps : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    (prune ps).slice.Pairwise (fun a b => Disjoint a.s b.s) := by
  have aux : ∀ (ps : PreSlice Q) (held : Option (PreEntry Q))
      (trailing : List ℕ) (acc : PruneWalkResult Q),
      ps.Pairwise (fun a b => Disjoint a.s b.s) →
      acc.sliceRev.Pairwise (fun a b => Disjoint a.s b.s) →
      (∀ h, held = some h →
        ∀ a ∈ acc.sliceRev, Disjoint h.s a.s) →
      (∀ e ∈ ps, ∀ h, held = some h → Disjoint e.s h.s) →
      (∀ e ∈ ps, ∀ a ∈ acc.sliceRev, Disjoint e.s a.s) →
      (pruneWalk ps held trailing acc).sliceRev.Pairwise
        (fun a b => Disjoint a.s b.s) := by
    intro ps
    induction ps with
    | nil =>
      intro held trailing acc hps hacc hheld hps_held hps_acc
      simp only [pruneWalk]
      cases held with
      | none => exact hacc
      | some h =>
        apply List.Pairwise.cons
        · intro b hb; exact hheld h rfl b hb
        · exact hacc
    | cons e rest ih =>
      intro held trailing acc hps hacc hheld hps_held hps_acc
      cases hps with
      | cons hps_hd hps_tl =>
        by_cases he : e.s.Nonempty
        · cases held with
          | none =>
            simp only [pruneWalk, he]
            exact ih (some e) []
              { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
              hps_tl hacc
              (fun h heq a ha => by
                injection heq with heq; subst heq; exact hps_acc e (by simp) a ha)
              (fun e' he' h heq => by
                injection heq with heq; subst heq; exact Disjoint.symm (hps_hd e' he'))
              (fun e' he' a ha => hps_acc e' (List.mem_cons_of_mem _ he') a ha)
          | some h =>
            simp only [pruneWalk, he]
            have he_h : Disjoint e.s h.s := hps_held e (by simp) h rfl
            have hnew_pw : (⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev).Pairwise
                (fun a b => Disjoint a.s b.s) :=
              List.Pairwise.cons (fun b hb => hheld h rfl b hb) hacc
            have hnew_held : ∀ h', some e = some h' →
              ∀ a ∈ (⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev),
              Disjoint h'.s a.s := by
              intro h' heq a ha; injection heq with heq; subst heq
              rw [List.mem_cons] at ha; rcases ha with rfl | ha_old
              · exact he_h
              · exact hps_acc e (by simp) a ha_old
            have hnew_ps_held : ∀ e' ∈ rest, ∀ h', some e = some h' →
              Disjoint e'.s h'.s := by
              intro e' he' h' heq; injection heq with heq; subst heq
              exact Disjoint.symm (hps_hd e' he')
            have hnew_ps_acc : ∀ e' ∈ rest, ∀ a ∈
              (⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev),
              Disjoint e'.s a.s := by
              intro e' he' a ha; rw [List.mem_cons] at ha
              rcases ha with rfl | ha_old
              · exact hps_held e' (List.mem_cons_of_mem _ he') h rfl
              · exact hps_acc e' (List.mem_cons_of_mem _ he') a ha_old
            exact ih (some e) []
              { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                          imgAlphaHat := e.r :: acc.imgAlphaHat }
              hps_tl hnew_pw hnew_held hnew_ps_held hnew_ps_acc
        · simp only [pruneWalk, he]
          exact ih held (e.r :: trailing)
            { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                        imgAlphaHat := e.r :: acc.imgAlphaHat }
            hps_tl hacc hheld
            (fun e' he' h hh => hps_held e' (List.mem_cons_of_mem _ he') h hh)
            (fun e' he' a ha => hps_acc e' (List.mem_cons_of_mem _ he') a ha)
  have hps_pw : ps.Pairwise (fun a b => Disjoint a.s b.s) := hps
  have hacc : ([] : PreSlice Q).Pairwise (fun a b => Disjoint a.s b.s) :=
    List.Pairwise.nil
  have hheld : ∀ h, (none : Option (PreEntry Q)) = some h →
    ∀ a ∈ ([] : PreSlice Q), Disjoint h.s a.s := by simp
  have hps_held : ∀ e ∈ ps, ∀ h, (none : Option (PreEntry Q)) = some h →
    Disjoint e.s h.s := by simp
  have hps_acc : ∀ e ∈ ps, ∀ a ∈ ([] : PreSlice Q), Disjoint e.s a.s := by simp
  have haux_result := aux ps none [] ⟨[], [], []⟩ hps_pw hacc hheld hps_held hps_acc
  change (prune ps).slice.Pairwise (fun a b => Disjoint a.s b.s)
  rw [show (prune ps).slice = (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse from rfl]
  have pw_rev : ∀ (l : PreSlice Q), l.Pairwise (fun a b => Disjoint a.s b.s) →
      l.reverse.Pairwise (fun a b => Disjoint a.s b.s) := by
    intro l h
    induction l with
    | nil => exact List.Pairwise.nil
    | cons hd tl ih =>
      cases h with
      | cons hhd htl =>
        rw [List.reverse_cons]
        have hcross : ∀ a ∈ tl.reverse, Disjoint a.s hd.s :=
          fun a ha => Disjoint.symm (hhd a (List.mem_reverse.mp ha))
        have pw_snoc : ∀ (l₁ : PreSlice Q) (x : PreEntry Q),
            l₁.Pairwise (fun a b => Disjoint a.s b.s) →
            (∀ a ∈ l₁, Disjoint a.s x.s) →
            (l₁ ++ [x]).Pairwise (fun a b => Disjoint a.s b.s) := by
          intro l₁ x hl₁ hcx
          induction l₁ with
          | nil => exact List.Pairwise.cons (fun b hb => by simp at hb) List.Pairwise.nil
          | cons y ys ihy =>
            cases hl₁ with
            | cons hyl hyt =>
              apply List.Pairwise.cons
              · intro b hb
                have : b ∈ ys ++ [x] := hb
                rw [List.mem_append] at this
                rcases this with hb_ys | hb_sing
                · exact hyl b hb_ys
                · rw [List.mem_cons] at hb_sing
                  rcases hb_sing with rfl | hnil
                  · exact hcx y (by simp)
                  · exact absurd hnil (by simp)
              · exact ihy hyt (fun a ha => hcx a (List.mem_cons_of_mem _ ha))
        exact pw_snoc tl.reverse hd (ih htl) hcross
  exact pw_rev _ haux_result

/-- **Position uniqueness by set (pruned slice):** if the input's sets are
    pairwise disjoint, then a set occurs at most once in the pruned slice
    (all slice entries are non-empty, so equal sets would contradict
    disjointness). -/
lemma prune_slice_set_injective (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hps : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (a b : ℕ) (ha : a < (prune ps).slice.length) (hb : b < (prune ps).slice.length)
    (h : ((prune ps).slice[a]'ha).s = ((prune ps).slice[b]'hb).s) : a = b := by
  have hpr := prune_slice_pairwise_disjoint ps hps
  have hne := prune_keeps_nonempty ps
  have h' : (List.get (prune ps).slice ⟨a, ha⟩).s = (List.get (prune ps).slice ⟨b, hb⟩).s := by
    rw [List.get_eq_getElem, List.get_eq_getElem]; exact h
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with hab | hab
  · have h_pair := List.pairwise_iff_get.mp hpr ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [← h', Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem ha)).ne_empty
  · have h_pair := List.pairwise_iff_get.mp hpr ⟨b, hb⟩ ⟨a, ha⟩ hab
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [h', Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem hb)).ne_empty


end classical

end LeanNbadet.Determinize
