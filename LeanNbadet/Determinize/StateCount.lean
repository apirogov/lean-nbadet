/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Exec
public import Mathlib.Data.Fintype.BigOperators

/-!
# State-count bound for valid slices

The finite state count behind the size-bounded DPA: a reachable pipeline
state is a *valid* slice, determined by the map sending each `q` to the
unique entry index containing it and that entry's rank.  This injects the
bounded valid states into `Q → Option (Fin n × Fin n)`, giving the
`(n²+1)^n` bound used by `exists_finite_dpa_card`.

**This is weaker than the bound in the thesis.**  `thm:det_correctness`
(determinization.tex:1308–1313) states the optimal `O(n!²)` bound, derived
there from Schewe's upper bound (`schewe2009tighter`, Prop. 2), Schewe's
lower bound (`schewe2014determinising`) and the ranked-slices ↔
ranked-Safra-trees isomorphism.  The bound proved here has the same exponent
order (`2^{O(n log n)}`) but is weaker by an exponential, not merely polynomial,
factor; reaching the literal `n!²` would require formalizing that isomorphism
and Schewe's count.

## Contents
- `occIdx`/`mem_occIdx`/`occIdx_card_le_one`/`occIdx_eq_singleton_of_mem`:
  validity gives each state at most one occurrence slot.
- `venc` and `venc_eq_some_iff`: the fiber encoding of a valid slice.
- `venc_injective`, the `Fintype` instance and `card_validState_le`.
-/

@[expose] public section

open Set Cslib Automata

namespace LeanNbadet.Determinize.Exec

section StateCount

variable [DecidableEq Q]

/-- The (at most one) index of an entry containing `q`. -/
def occIdx (ps : ESlice Q) (q : Q) : Finset (Fin ps.length) :=
  Finset.univ.filter (fun i => q ∈ (ps.get i).s)

lemma mem_occIdx {ps : ESlice Q} {q : Q} {i : Fin ps.length} :
    i ∈ occIdx ps q ↔ q ∈ (ps.get i).s := by
  simp [occIdx]

lemma occIdx_card_le_one {ps : ESlice Q} (hv : SliceValid ps) (q : Q) :
    (occIdx ps q).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hij
  have hiq : q ∈ (ps.get i).s := mem_occIdx.mp hi
  have hjq : q ∈ (ps.get j).s := mem_occIdx.mp hj
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
  · have hd := (List.pairwise_iff_getElem.mp hv.2) i j i.isLt j.isLt hlt
    exact Finset.disjoint_left.mp hd hiq hjq
  · have hd := (List.pairwise_iff_getElem.mp hv.2) j i j.isLt i.isLt hgt
    exact Finset.disjoint_left.mp hd hjq hiq

lemma occIdx_eq_singleton_of_mem {ps : ESlice Q} (hv : SliceValid ps) {q : Q}
    {i : Fin ps.length} (hq : q ∈ (ps.get i).s) : occIdx ps q = {i} := by
  have hcard := occIdx_card_le_one hv q
  rw [Finset.eq_singleton_iff_unique_mem]
  exact ⟨mem_occIdx.mpr hq,
    fun j hj => Finset.card_le_one.mp hcard j hj i (mem_occIdx.mpr hq)⟩

/-- The fiber encoding of a bounded valid state: `q` maps to its entry index
    and that entry's rank, or `none` when `q` occurs in no entry. -/
noncomputable def venc (n : ℕ)
    (c : {c : DState Q // c.val.length ≤ n ∧ SliceValid c.val}) :
    Q → Option (Fin n × Fin n) :=
  fun q =>
    if h : (occIdx c.val.val q).Nonempty then
      let i := (occIdx c.val.val q).min' h
      some (⟨i.val, lt_of_lt_of_le i.isLt c.property.1⟩,
            ⟨(c.val.val.get i).r, lt_of_lt_of_le (c.val.property i) c.property.1⟩)
    else none

lemma venc_eq_some_iff {n : ℕ}
    (c : {c : DState Q // c.val.length ≤ n ∧ SliceValid c.val}) (q : Q)
    (j' : Fin n) (r' : Fin n) :
    venc (Q := Q) n c q = some (j', r') ↔
      ∃ (i : Fin c.val.val.length),
        (i : ℕ) = (j' : ℕ) ∧ (c.val.val.get i).r = (r' : ℕ) ∧
        occIdx c.val.val q = {i} := by
  constructor
  · by_cases hne : (occIdx c.val.val q).Nonempty
    · set i : Fin c.val.val.length := (occIdx c.val.val q).min' hne with hi_def
      have hsome : venc (Q := Q) n c q
          = some (⟨i.val, lt_of_lt_of_le i.isLt c.property.1⟩,
              ⟨(c.val.val.get i).r, lt_of_lt_of_le (c.val.property i) c.property.1⟩) := by
        unfold venc
        rw [dite_eq_left hne]
      intro h
      have hpair := Option.some.inj (hsome.symm.trans h)
      have hval : (i : ℕ) = (j' : ℕ) :=
        congrArg Fin.val (congrArg Prod.fst hpair)
      have hrank : (c.val.val.get i).r = (r' : ℕ) :=
        congrArg Fin.val (congrArg Prod.snd hpair)
      have hocc : occIdx c.val.val q = {i} := by
        have hcard := occIdx_card_le_one c.property.2 q
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨by rw [hi_def]; exact Finset.min'_mem _ hne,
          fun j hj => Finset.card_le_one.mp hcard j hj i
            (by rw [hi_def]; exact Finset.min'_mem _ hne)⟩
      exact ⟨i, hval, hrank, hocc⟩
    · unfold venc
      rw [dite_eq_right hne]
      intro h
      exact absurd h (by simp)
  · rintro ⟨i, hval, hrank, hocc⟩
    have hne : (occIdx c.val.val q).Nonempty := by
      rw [hocc]
      exact Finset.singleton_nonempty i
    have hmin : (occIdx c.val.val q).min' hne = i := by
      refine (Finset.min'_eq_iff (s := occIdx c.val.val q) (H := hne) i).mpr ⟨?_, ?_⟩
      · rw [hocc]
        exact Finset.mem_singleton_self i
      · intro b hb
        rw [hocc] at hb
        rw [Finset.mem_singleton] at hb
        subst hb
        exact le_rfl
    unfold venc
    rw [dite_eq_left hne]
    refine congrArg some (Prod.ext ?_ ?_)
    · exact Fin.ext ((congrArg Fin.val hmin).trans hval)
    · exact Fin.ext ((congrArg (fun f : Fin c.val.val.length =>
        (c.val.val.get f).r) hmin).trans hrank)

lemma venc_injective (n : ℕ) : Function.Injective (venc (Q := Q) n) := by
  intro a b hab
  have hiff : ∀ (i : ℕ) (hi : i < n) (q : Q),
      (∃ h : i < a.val.val.length, q ∈ (a.val.val[i]'h).s) ↔
      (∃ h : i < b.val.val.length, q ∈ (b.val.val[i]'h).s) := by
    intro i hi q
    constructor
    · rintro ⟨ha, hq⟩
      have hva : venc (Q := Q) n a q
          = some (⟨i, hi⟩, ⟨(a.val.val.get ⟨i, ha⟩).r,
              lt_of_lt_of_le (a.val.property ⟨i, ha⟩) a.property.1⟩) :=
        (venc_eq_some_iff a q ⟨i, hi⟩ _).mpr
          ⟨⟨i, ha⟩, rfl, rfl, occIdx_eq_singleton_of_mem a.property.2 hq⟩
      obtain ⟨i', hval, -, hocc'⟩ :=
        (venc_eq_some_iff b q ⟨i, hi⟩ _).mp (by rw [← hab]; exact hva)
      have hval' : (i' : ℕ) = i := by simpa using hval
      have hb : i < b.val.val.length := by have := i'.isLt; omega
      refine ⟨hb, ?_⟩
      have hmem : q ∈ (b.val.val.get i').s :=
        mem_occIdx.mp (hocc' ▸ Finset.mem_singleton_self i')
      have heq : i' = (⟨i, hb⟩ : Fin b.val.val.length) := Fin.ext hval
      rw [heq] at hmem
      simpa only [List.get_eq_getElem] using hmem
    · rintro ⟨hb, hq⟩
      have hvb : venc (Q := Q) n b q
          = some (⟨i, hi⟩, ⟨(b.val.val.get ⟨i, hb⟩).r,
              lt_of_lt_of_le (b.val.property ⟨i, hb⟩) b.property.1⟩) :=
        (venc_eq_some_iff b q ⟨i, hi⟩ _).mpr
          ⟨⟨i, hb⟩, rfl, rfl, occIdx_eq_singleton_of_mem b.property.2 hq⟩
      obtain ⟨i', hval, -, hocc'⟩ :=
        (venc_eq_some_iff a q ⟨i, hi⟩ _).mp (by rw [hab]; exact hvb)
      have hval' : (i' : ℕ) = i := by simpa using hval
      have ha : i < a.val.val.length := by have := i'.isLt; omega
      refine ⟨ha, ?_⟩
      have hmem : q ∈ (a.val.val.get i').s :=
        mem_occIdx.mp (hocc' ▸ Finset.mem_singleton_self i')
      have heq : i' = (⟨i, ha⟩ : Fin a.val.val.length) := Fin.ext hval
      rw [heq] at hmem
      simpa only [List.get_eq_getElem] using hmem
  apply Subtype.ext
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · by_cases ha : i < a.val.val.length
    · obtain ⟨q, hq⟩ := a.property.2.1 ⟨i, ha⟩
      obtain ⟨hb, -⟩ := (hiff i hi q).mp ⟨ha, hq⟩
      have hset : (a.val.val.get ⟨i, ha⟩).s = (b.val.val.get ⟨i, hb⟩).s := by
        ext q'
        constructor
        · intro hq'
          exact ((hiff i hi q').mp ⟨ha, hq'⟩).choose_spec
        · intro hq'
          exact ((hiff i hi q').mpr ⟨hb, hq'⟩).choose_spec
      have hva : venc (Q := Q) n a q
          = some (⟨i, hi⟩, ⟨(a.val.val.get ⟨i, ha⟩).r,
              lt_of_lt_of_le (a.val.property ⟨i, ha⟩) a.property.1⟩) :=
        (venc_eq_some_iff a q ⟨i, hi⟩ _).mpr
          ⟨⟨i, ha⟩, rfl, rfl, occIdx_eq_singleton_of_mem a.property.2 hq⟩
      obtain ⟨i'', hval'', hrank'', -⟩ :=
        (venc_eq_some_iff b q ⟨i, hi⟩ _).mp (by rw [← hab]; exact hva)
      have hrank : (a.val.val.get ⟨i, ha⟩).r = (b.val.val.get ⟨i, hb⟩).r := by
        have heq : i'' = (⟨i, hb⟩ : Fin b.val.val.length) := Fin.ext hval''
        rw [heq] at hrank''
        exact hrank''.symm
      rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
      exact congrArg some (congrArg₂ EEntry.mk hset hrank)
    · have hb : ¬ i < b.val.val.length := by
        intro hb
        obtain ⟨q, hq⟩ := b.property.2.1 ⟨i, hb⟩
        exact ha ((hiff i hi q).mpr ⟨hb, hq⟩).choose
      rw [List.getElem?_eq_none (by omega : a.val.val.length ≤ i),
        List.getElem?_eq_none (by omega : b.val.val.length ≤ i)]
  · rw [List.getElem?_eq_none (by have := a.property.1; omega),
      List.getElem?_eq_none (by have := b.property.1; omega)]

/-- **The bounded valid states form a finite type** (via the fiber encoding). -/
noncomputable instance [Fintype Q] (n : ℕ) :
    Fintype {c : DState Q // c.val.length ≤ n ∧ SliceValid c.val} :=
  Fintype.ofInjective (venc (Q := Q) n) (venc_injective n)

/-- **State-count bound:** the bounded valid states number at most
    `(|Q|² + 1)^{|Q|}` — i.e. `2^{O(|Q| log |Q|)}`.  (Weaker than the
    thesis's optimal `O(n!²)`; see the section header.) -/
theorem card_validState_le [Fintype Q] (n : ℕ) :
    Fintype.card {c : DState Q // c.val.length ≤ n ∧ SliceValid c.val}
      ≤ (n * n + 1) ^ Fintype.card Q := by
  calc Fintype.card {c : DState Q // c.val.length ≤ n ∧ SliceValid c.val}
      ≤ Fintype.card (Q → Option (Fin n × Fin n)) :=
        Fintype.card_le_of_injective _ (venc_injective n)
    _ = (n * n + 1) ^ Fintype.card Q := by
        simp [Fintype.card_pi, Fintype.card_option, Fintype.card_prod]

end StateCount

end LeanNbadet.Determinize.Exec
