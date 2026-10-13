/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.Normalize
public import Cslib.Computability.Automata.NA.Basic

/-!
# Prune invariants: survival, green/red, and rank origin

## Contents
- Non-emptiness of `prune` (`pruneWalk_keeps_nonempty`, `prune_keeps_nonempty`)
  and survival of non-empty entries (`nonempty_entry_survives_prune_rank_le`,
  `nonempty_entry_survives_prune`, `prune_absorb_empty_rank_le`).
- `domRank`/green/red interaction (`domRank_le_of_green`, `red_iff`).
- `imgAlphaHat`/`ranksAtEmpty` membership and per-entry rank facts.
- Rank origin below `domRank` (`rank_lt_k_in_slice`, `pruned_lt_domRank_origin`)
  and the consolidation tracking lemmas (det:1479–1496).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

section classical

attribute [local instance] Classical.propDecidable

/-! ## Pre-slice → Component (closing the loop) + pipeline invariants -/

/-! ### Pipeline invariants: non-emptiness (used by `preSliceToComponent`) -/


/-- General invariant of `pruneWalk`: every entry in the result's `sliceRev`
    is non-empty, *provided* (a) every entry already in `acc.sliceRev` is
    non-empty, and (b) if `held = some e` then `e.s.Nonempty`.
    Proved by structural induction on the pre-slice. -/
private lemma pruneWalk_keeps_nonempty
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ (ps : PreSlice Q) (held : Option (PreEntry Q)) (trailing : List ℕ)
      (acc : PruneWalkResult Q),
      (∀ e, held = some e → e.s.Nonempty) →
      (∀ e ∈ acc.sliceRev, e.s.Nonempty) →
      ∀ e ∈ (pruneWalk ps held trailing acc).sliceRev, e.s.Nonempty := by
  intro ps
  induction ps with
  | nil =>
    intro held trailing acc hheld hacc e he
    simp only [pruneWalk] at he
    cases held with
    | none => exact hacc e he
    | some entry =>
      simp only [List.mem_cons] at he
      rcases he with rfl | htail
      · exact hheld entry rfl
      · exact hacc e htail
  | cons e rest ih =>
    intro held trailing acc hheld hacc entry hentry
    simp only [pruneWalk] at hentry
    by_cases he : e.s.Nonempty
    · simp only [↓ite_eq_left he] at hentry
      have hheldE : ∀ e', some e = some e' → e'.s.Nonempty := fun e' hrfl => by
        injection hrfl with h; subst h; exact he
      cases held with
      | none =>
        exact ih (some e) []
          { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
          hheldE hacc _ hentry
      | some h =>
        exact ih (some e) []
          { acc with sliceRev    := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                      imgAlphaHat := e.r :: acc.imgAlphaHat }
          hheldE
          (fun e' he' => by
            simp only [List.mem_cons] at he'
            rcases he' with rfl | htail'
            · exact hheld h rfl
            · exact hacc e' htail')
          entry hentry
    · simp only [↓ite_eq_right he] at hentry
      exact ih held (e.r :: trailing)
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                    imgAlphaHat  := e.r :: acc.imgAlphaHat }
        hheld hacc _ hentry

/-- Non-empty children survive `prune`; the pruned slice contains exactly the
    non-empty entries from the pre-slice (det:410–414). -/
lemma prune_keeps_nonempty (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ e ∈ (prune ps).slice, e.s.Nonempty := by
  intro e he
  change e ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse at he
  rw [List.mem_reverse] at he
  exact pruneWalk_keeps_nonempty ps none [] ⟨[], [], []⟩
    (fun _ h => by simp at h)
    (fun _ h => by simp at h)
    e he

/-- **B1 helper (strengthened): Non-empty entry survives prune with same set
    AND rank `≤` the original rank.**

    Rank consolidation (`min` over trailing empties) can only *decrease* a rank
    (det:413–414), so the surviving entry `e'` satisfies `e'.r ≤ e.r`. This is
    the key bound for cross-component monotonicity (right-child case). -/
lemma nonempty_entry_survives_prune_rank_le (ps : PreSlice Q) (e : PreEntry Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (he : e ∈ ps) (hne : e.s.Nonempty) :
    ∃ e' ∈ (prune ps).slice, e'.s = e.s ∧ e'.r ≤ e.r := by
  -- Helper: pruneWalk preserves elements already in acc.sliceRev (rank unchanged).
  have h_preserve : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q) (x : PreEntry Q),
      x ∈ ac.sliceRev → x ∈ (pruneWalk l held tr ac).sliceRev :=
    fun l held tr ac x hx => sliceRev_subset_pruneWalk l held tr ac hx
  -- Helper: held non-empty entries are emitted with rank ≤ held.r.
  have h_held : ∀ (l : PreSlice Q) (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q),
      h.s.Nonempty → ∃ e' ∈ (pruneWalk l (some h) tr ac).sliceRev,
        e'.s = h.s ∧ e'.r ≤ h.r := by
    intro l h tr ac hne
    induction l generalizing h tr ac with
    | nil =>
      simp only [pruneWalk]
      exact ⟨⟨h.s, (h.r :: tr).minD h.r⟩, List.mem_cons_self, rfl,
             List.minD_cons_le h.r h.r tr⟩
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓ite_eq_left hhd]
        exact ⟨⟨h.s, (h.r :: tr).minD h.r⟩,
          h_preserve tl (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            ⟨h.s, (h.r :: tr).minD h.r⟩ List.mem_cons_self,
          rfl, List.minD_cons_le h.r h.r tr⟩
      · simp only [↓ite_eq_right hhd]
        exact ih h (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat } hne
  -- Main: any non-empty entry in ps is emitted with rank ≤ its original rank.
  have h_main : ∀ (ps : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q) (t : PreEntry Q),
      t ∈ ps → t.s.Nonempty → ∃ e' ∈ (pruneWalk ps held tr ac).sliceRev,
        e'.s = t.s ∧ e'.r ≤ t.r := by
    intro ps
    induction ps with
    | nil =>
      intro held tr ac t ht hne
      simp at ht
    | cons hd tl ih =>
      intro held tr ac t ht hne
      simp only [List.mem_cons] at ht
      rcases ht with (rfl | htl)
      · simp only [pruneWalk]
        by_cases hhd : t.s.Nonempty
        · simp only [↓ite_eq_left hhd]
          cases held with
          | none =>
            exact h_held tl t [] { ac with imgAlphaHat := t.r :: ac.imgAlphaHat } hne
          | some h =>
            exact h_held tl t []
              { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                         imgAlphaHat := t.r :: ac.imgAlphaHat } hhd
        · contradiction
      · simp only [pruneWalk]
        by_cases hhd : hd.s.Nonempty
        · simp only [↓ite_eq_left hhd]
          cases held with
          | none =>
            exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
              t htl hne
          | some h =>
            exact ih (some hd) []
              { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                         imgAlphaHat := hd.r :: ac.imgAlphaHat } t htl hne
        · simp only [↓ite_eq_right hhd]
          exact ih held (hd.r :: tr)
            { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat } t htl hne
  -- Apply to our case
  have : ∃ e' ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev, e'.s = e.s ∧ e'.r ≤ e.r :=
    h_main ps none [] ⟨[], [], []⟩ e he hne
  obtain ⟨e', he', he'_eq, he'_le⟩ := this
  refine ⟨e', ?_, he'_eq, he'_le⟩
  simp only [prune]
  rw [List.mem_reverse]
  exact he'

/-- **B1 helper: Non-empty entry survives prune with same set.**
    
    If an entry `e` is in the pre-slice and `e.s` is non-empty, then there
    exists an entry in the pruned slice with the SAME set (only the rank may
    change due to consolidation).
    
    *Thesis meaning (det:410–414):* `prune` drops EMPTY entries but preserves
    the `.s` field of non-empty entries. The rank consolidation (`min` over
    trailing empties) only affects `.r`, not `.s`. -/
lemma nonempty_entry_survives_prune (ps : PreSlice Q) (e : PreEntry Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (he : e ∈ ps) (hne : e.s.Nonempty) :
    ∃ e' ∈ (prune ps).slice, e'.s = e.s := by
  obtain ⟨e', hm, hs, _⟩ := nonempty_entry_survives_prune_rank_le ps e he hne
  exact ⟨e', hm, hs⟩
/-- **Absorber bound (consolidation floor over an absorbed empty):** if the
    non-empty entry `h` sits at position `i`, the empty entry `e` at position
    `j > i`, and every entry strictly between them is empty, then `e` falls
    into `h`'s trailing consolidation window, so the entry emitted for `h`'s
    slot has rank `≤ e.r` (the consolidated rank is `min(h.r :: trailing)` and
    `e.r` lies in the trailing list; thesis det:413–414). This is the
    "surviving entry's α̃ is at most the rank of any empty entry it absorbs"
    bound used for the ≥k parent case. -/
lemma prune_absorb_empty_rank_le (ps : PreSlice Q) (i j : ℕ) (h e : PreEntry Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hi : ps[i]? = some h) (hj : ps[j]? = some e) (hij : i < j)
    (hwin : ∀ i' : ℕ, i < i' → i' < j → ∀ x : PreEntry Q,
      ps[i']? = some x → ¬ x.s.Nonempty)
    (hne : h.s.Nonempty) (he_empty : ¬ e.s.Nonempty) :
    ∃ e' ∈ (prune ps).slice, e'.s = h.s ∧ e'.r ≤ e.r := by
  obtain ⟨hilen, hheq⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjlen, hjeq⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨s, hs_mem, hs_set, hs_rle⟩ :=
    prune_survivor_le_of_empty_between ps i j hilen hjlen hij
      (by rw [hheq]; exact hne)
      (by rw [hjeq]; exact he_empty)
      (fun m him hmj hm =>
        hwin m him hmj (ps[m]'hm) (List.getElem?_eq_getElem hm))
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [prune_slice]
    exact List.mem_reverse.mpr hs_mem
  · rw [hs_set, hheq]
  · rw [← hjeq]
    exact hs_rle
lemma domRank_le_of_green (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).green) :
    (prune ps).domRank ≤ r := by
  rw [prune_green, Set.mem_ofPred_eq] at hr
  rw [prune_domRank]
  exact List.minD_le_of_mem _ _ r (List.mem_append_left _ hr)

/-- **Dominating rank is at most any red rank:** If `r` is red
    (i.e. `r ∈ R`), then `domRank = minD (2|Q|+1) (G ++ R) ≤ r`, since `r ∈ R → r ∈ G ++ R`
    and the minimum is at most every element. -/
lemma domRank_le_of_red (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).red) :
    (prune ps).domRank ≤ r := by
  rw [prune_red, Set.mem_ofPred_eq] at hr
  rw [prune_domRank]
  exact List.minD_le_of_mem _ _ r (List.mem_append_right _ hr)

/-- **Red ranks are exactly the `img(α̂)` ranks that did not survive. -/
lemma red_iff (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) :
    r ∈ (prune ps).red ↔
      r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat ∧
      r ∉ (prune ps).slice.map (·.r) := by
  simp only [prune_red, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]

/-- `imgAlphaHat` grows along `pruneWalk`. -/
lemma imgAlphaHat_subset_pruneWalk (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) :
    ac.imgAlphaHat ⊆ (pruneWalk l held tr ac).imgAlphaHat := by
  induction l generalizing held tr ac with
  | nil => simp only [pruneWalk]; cases held <;> simp
  | cons hd tl ih =>
    simp only [pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · rw [ite_eq_left hhd]
      cases held with
      | none =>
        have := ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
        intro x hx
        exact this (List.mem_cons_of_mem _ hx)
      | some h =>
        have :=
            ih (some hd) []
                { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat :=
                hd.r :: ac.imgAlphaHat }
        intro x hx
        exact this (List.mem_cons_of_mem _ hx)
    · rw [ite_eq_right hhd]
      have :=
          ih held (hd.r :: tr)
              { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r ::
              ac.imgAlphaHat }
      intro x hx
      exact this (List.mem_cons_of_mem _ hx)

/-- `ranksAtEmpty` grows along `pruneWalk`. -/
lemma ranksAtEmpty_subset_pruneWalk (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) :
    ac.ranksAtEmpty ⊆ (pruneWalk l held tr ac).ranksAtEmpty := by
  induction l generalizing held tr ac with
  | nil => simp only [pruneWalk]; cases held <;> simp
  | cons hd tl ih =>
    simp only [pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · rw [ite_eq_left hhd]
      cases held with
      | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
      | some h =>
        exact ih (some hd) []
          { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat }
    · rw [ite_eq_right hhd]
      have :=
          ih held (hd.r :: tr)
              { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r ::
              ac.imgAlphaHat }
      intro x hx
      exact this (List.mem_cons_of_mem _ hx)

/-- Every entry's rank lands in `imgAlphaHat` (= `img(α̂)`). -/
lemma imgAlphaHat_mem_of_mem (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) :
    e.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat := by
  have h : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q), e ∈ l →
      e.r ∈ (pruneWalk l held tr ac).imgAlphaHat := by
    intro l held tr ac he'
    induction l generalizing held tr ac with
    | nil => exact absurd he' (by simp)
    | cons hd tl ih =>
      simp only [pruneWalk]
      rcases List.mem_cons.mp he' with rfl | htl
      · by_cases hhd : e.s.Nonempty
        · rw [ite_eq_left hhd]
          cases held with
          | none =>
            exact imgAlphaHat_subset_pruneWalk tl (some e) [] _ List.mem_cons_self
          | some hh =>
            exact imgAlphaHat_subset_pruneWalk tl (some e) [] _ List.mem_cons_self
        · rw [ite_eq_right hhd]
          exact imgAlphaHat_subset_pruneWalk tl held (e.r :: tr) _ List.mem_cons_self
      · by_cases hhd : hd.s.Nonempty
        · rw [ite_eq_left hhd]
          cases held with
          | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
          | some hh =>
            exact ih (some hd) []
              { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev,
                         imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
        · rw [ite_eq_right hhd]
          exact ih held (hd.r :: tr)
              { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r ::
              ac.imgAlphaHat } htl
  exact h ps none [] ⟨[], [], []⟩ he


/-- **Converse of `imgAlphaHat_mem_of_mem`:** every rank in `imgAlphaHat` is the
    rank of some step entry (`img(α̂)` is exactly the set of step ranks).
    Needed to exhibit the rank-`k` entry in the k-never-red argument
    (det:1518–1532). -/
lemma imgAlphaHat_rank_of_entry (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat) :
    ∃ e ∈ ps, e.r = r := by
  have h : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q), r ∈ (pruneWalk l held tr ac).imgAlphaHat →
      r ∈ ac.imgAlphaHat ∨ ∃ e ∈ l, e.r = r := by
    intro l held tr ac
    induction l generalizing held tr ac with
    | nil =>
      simp only [pruneWalk]
      cases held with
      | none => intro h'; exact Or.inl h'
      | some e => intro h'; exact Or.inl h'
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · rw [ite_eq_left hhd]
        cases held with
        | none =>
          have h' := ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
          intro hr'
          rcases h' hr' with hmem | hex
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩
            · exact Or.inl hmem'
          · obtain ⟨e, hem, hrr⟩ := hex
            exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, hrr⟩
        | some hh =>
          have h' :=
              ih (some hd) []
                  { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat
                  := hd.r :: ac.imgAlphaHat }
          intro hr'
          rcases h' hr' with hmem | hex
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩
            · exact Or.inl hmem'
          · obtain ⟨e, hem, hrr⟩ := hex
            exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, hrr⟩
      · rw [ite_eq_right hhd]
        have h' :=
            ih held (hd.r :: tr)
                { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r ::
                ac.imgAlphaHat }
        intro hr'
        rcases h' hr' with hmem | hex
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩
          · exact Or.inl hmem'
        · obtain ⟨e, hem, hrr⟩ := hex
          exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, hrr⟩
  rcases h ps none [] ⟨[], [], []⟩ hr with h' | hex
  · exact absurd h' (by simp : ¬ (r ∈ (⟨[], [], []⟩ : PruneWalkResult Q).imgAlphaHat))
  · exact hex


/-- **Every component rank below k survives the prune** (k-never-red asset):
    a position j with rank r < k has its RC entry in the step with rank r;
    if r were not in img(α̃), r would be red (r ∈ img(α̂), r ∉ img(α̃)),
    forcing domRank ≤ r < k — contradicting domRank ≥ k.  Hence r ∈ img(α̃). -/
lemma rank_lt_k_in_slice {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (j : Fin c.arity) :
    (c.rank j : ℕ) < k →
    (c.rank j : ℕ) ∈ (prune (step nba c x)).slice.map (·.r) := by
  intro hjk
  have he : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) ∈ step nba c x := by
    rw [List.mem_iff_getElem?]
    refine ⟨2 * (j : ℕ) + 1, ?_⟩
    exact step_getElem?_rightChild nba c x j
  have hhat : (c.rank j : ℕ)
      ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).imgAlphaHat :=
    imgAlphaHat_mem_of_mem (step nba c x) _ he
  by_contra hnot
  have hred : (c.rank j : ℕ) ∈ (prune (step nba c x)).red :=
    (red_iff (step nba c x) _).mpr ⟨hhat, hnot⟩
  have := domRank_le_of_red (step nba c x) _ hred
  omega

/-- Every empty entry's rank lands in `ranksAtEmpty`. -/
lemma ranksAtEmpty_mem_of_empty (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) (hne : ¬ e.s.Nonempty) :
    e.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := by
  have h : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q), e ∈ l →
      e.r ∈ (pruneWalk l held tr ac).ranksAtEmpty := by
    intro l held tr ac he'
    induction l generalizing held tr ac with
    | nil => exact absurd he' (by simp)
    | cons hd tl ih =>
      simp only [pruneWalk]
      rcases List.mem_cons.mp he' with rfl | htl
      · rw [ite_eq_right hne]
        exact ranksAtEmpty_subset_pruneWalk tl held (e.r :: tr) _ List.mem_cons_self
      · by_cases hhd : hd.s.Nonempty
        · rw [ite_eq_left hhd]
          cases held with
          | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
          | some hh =>
            exact ih (some hd) []
              { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev,
                         imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
        · rw [ite_eq_right hhd]
          exact ih held (hd.r :: tr)
              { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r ::
              ac.imgAlphaHat } htl
  exact h ps none [] ⟨[], [], []⟩ he

/-- **Entries with rank below the dominating rank are non-empty (det:1479–1482):**
    if `e.r < domRank`, then `e` cannot be empty — its rank would be at-empty, and
    either green (if it survives in the image) or red (if not), in both cases
    forcing `domRank ≤ e.r`. This is the thesis's "no rank `< k_i` marked an
    empty set after `step`". -/
lemma nonempty_of_rank_lt_domRank (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) (hr : e.r < (prune ps).domRank) :
    e.s.Nonempty := by
  by_contra hne
  have h_rae := ranksAtEmpty_mem_of_empty ps e he hne
  have h_hat := imgAlphaHat_mem_of_mem ps e he
  by_cases himg : e.r ∈ (prune ps).slice.map (·.r)
  · have h_green : e.r ∈ (prune ps).green :=
      (green_iff_in_slice_and_ranksAtEmpty ps e.r).mpr ⟨himg, h_rae⟩
    have := domRank_le_of_green ps e.r h_green
    omega
  · have h_red : e.r ∈ (prune ps).red :=
      (red_iff ps e.r).mpr ⟨h_hat, himg⟩
    have := domRank_le_of_red ps e.r h_red
    omega

/-- **Consolidated rank tracking:** For any rank `r` in the surviving slice,
    either `r` was the original rank of some non-empty entry in `ps`, or
    `r ∈ ranksAtEmpty` (it came from a trailing empty through consolidation).

    This is the key plumbing fact: it connects surviving ranks to either
    non-empty entries (original ranks) or empty entries (ranksAtEmpty).
    Combined with `green_iff_in_slice_and_ranksAtEmpty`, this gives:
    if `r` is in the surviving slice and `r` came from a trailing empty,
    then `r` is GREEN. -/
lemma consolidated_rank_tracking (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).slice.map (·.r)) :
    r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty ∨
    ∃ e ∈ ps, e.s.Nonempty ∧ e.r = r := by
  -- A surviving entry's consolidated rank is min(held.r :: trailing).
  -- If min = held.r: r is the original rank of a non-empty entry (the held one).
  -- If min ∈ trailing: r is a trailing empty's rank → in ranksAtEmpty.
  -- Key invariant: trailing ranks are always in ranksAtEmpty (both added together).
  -- We prove by induction on pruneWalk, tracking the held entry.
  have h_main : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      (∀ e, held = some e → e.s.Nonempty) →
      (∀ e, held = some e → e ∈ ps) →
      (∀ e ∈ l, e ∈ ps) →
      (∀ x ∈ tr, x ∈ ac.ranksAtEmpty) →
      (∀ x ∈ ac.sliceRev.map (·.r),
        x ∈ ac.ranksAtEmpty ∨ ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x) →
      ∀ x ∈ (pruneWalk l held tr ac).sliceRev.map (·.r),
        x ∈ (pruneWalk l held tr ac).ranksAtEmpty ∨
        (∃ e, held = some e ∧ e.r = x) ∨
        ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x := by
    intro l held tr ac hheld hheld_mem hsub htr hac
    induction l generalizing held tr ac with
    | nil =>
      intro x hx
      simp only [pruneWalk] at hx
      cases held with
      | none =>
        simp only [] at hx
        -- pruneWalk [] none tr ac = ac, so hx : x ∈ ac.sliceRev.map(·.r)
        -- ranksAtEmpty unchanged, so use hac
        rcases hac x hx with h | hne
        · left; exact h
        · right; right; exact hne
      | some e =>
        simp only [List.map_cons, List.mem_cons] at hx
        obtain heq_r | htail := hx
        · subst heq_r
          by_cases heq : e.r = (e.r :: tr).minD e.r
          · right; left; exact ⟨e, rfl, heq⟩
          · have h_in_tr : (e.r :: tr).minD e.r ∈ tr :=
              List.minD_cons_neq_mem tr rfl (fun h' => heq h'.symm)
            left; exact htr _ h_in_tr
        · -- x ∈ ac.sliceRev.map(·.r): use hac
          rcases hac x htail with h | hne
          · left; exact h
          · right; right; exact hne
    | cons hd tl ih =>
      intro x hx
      simp only [pruneWalk] at hx
      by_cases hhd : hd.s.Nonempty
      · simp only [pruneWalk, ↓ite_eq_left hhd] at hx ⊢
        cases held with
        | none =>
          have hheldE : ∀ e', some hd = some e' → e'.s.Nonempty := by
            intro e' heq; injection heq with heq; subst heq; exact hhd
          have hheldE' : ∀ e', some hd = some e' → e' ∈ ps := by
            intro e' heq; injection heq with heq; subst heq; exact hsub hd (by simp : hd ∈ hd :: tl)
          have hsub' : ∀ e ∈ tl, e ∈ ps := fun e he => hsub e (List.mem_cons_of_mem _ he)
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          have := ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
            hheldE hheldE' hsub' htr' hac x hx
          rcases this with h | ⟨e, heq, hrfl⟩ | hne
          · left; exact h
          · right; right; injection heq with heq; subst heq
            exact ⟨hd, hsub hd (show hd ∈ hd :: tl from List.mem_cons_self), hhd, hrfl⟩
          · right; right; exact hne
        | some h =>
          have hheldE : ∀ e', some hd = some e' → e'.s.Nonempty := by
            intro e' heq; injection heq with heq; subst heq; exact hhd
          have hheldE' : ∀ e', some hd = some e' → e' ∈ ps := by
            intro e' heq; injection heq with heq; subst heq; exact hsub hd (by simp : hd ∈ hd :: tl)
          have hsub' : ∀ e ∈ tl, e ∈ ps := fun e he => hsub e (List.mem_cons_of_mem _ he)
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          have hac' : ∀ (x : ℕ),
              x ∈ (⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev).map (·.r) →
              x ∈ ac.ranksAtEmpty ∨ ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x := by
            intro x' hx'
            simp only [List.map_cons, List.mem_cons] at hx'
            obtain heq_r | htail := hx'
            · subst heq_r
              by_cases heq : h.r = (h.r :: tr).minD h.r
              · right; exact ⟨h, hheld_mem h rfl, hheld h rfl, heq⟩
              · have h_in_tr : (h.r :: tr).minD h.r ∈ tr :=
                  List.minD_cons_neq_mem tr rfl (fun h' => heq h'.symm)
                left; exact htr _ h_in_tr
            · rcases hac x' htail with h | hne
              · left; exact h
              · right; exact hne
          have := ih (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat } hheldE hheldE' hsub' htr' hac' x hx
          rcases this with h | ⟨e, heq, hrfl⟩ | hne
          · left; exact h
          · right; right; injection heq with heq; subst heq
            exact ⟨hd, hsub hd (show hd ∈ hd :: tl from List.mem_cons_self), hhd, hrfl⟩
          · right; right; exact hne
      · simp only [pruneWalk, ↓ite_eq_right hhd] at hx ⊢
        have hsub' : ∀ e ∈ tl, e ∈ ps := fun e he => hsub e (List.mem_cons_of_mem _ he)
        have htr' : ∀ (x : ℕ), x ∈ (hd.r :: tr) → x ∈ (hd.r :: ac.ranksAtEmpty) := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | htr_y
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htr y htr_y)
        have hac' : ∀ (x : ℕ), x ∈ ac.sliceRev.map (·.r) →
            x ∈ (hd.r :: ac.ranksAtEmpty) ∨ ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x := by
          intro y hy
          rcases hac y hy with h | hne
          · left; exact List.mem_cons_of_mem _ h
          · right; exact hne
        have := ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat } hheld hheld_mem hsub' htr' hac' x hx
        rcases this with h | ⟨e, heq, hrfl⟩ | hne
        · left; exact h
        · right; left; exact ⟨e, heq, hrfl⟩
        · right; right; exact hne
  -- Apply to initial configuration
  have hheld : ∀ e, (none : Option (PreEntry Q)) = some e → e.s.Nonempty := by simp
  have hheld_mem : ∀ e, (none : Option (PreEntry Q)) = some e → e ∈ ps := by simp
  have htr : ∀ (x : ℕ), x ∈ ([] : List ℕ) →
      x ∈ (⟨[], [], []⟩ : PruneWalkResult Q).ranksAtEmpty := by simp
  have h_slice : (prune ps).slice =
      (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  rw [h_slice, List.map_reverse, List.mem_reverse] at hr
  have hac : ∀ (x : ℕ), x ∈ ([] : List (PreEntry Q)).map (·.r) →
      x ∈ (⟨[], [], []⟩ : PruneWalkResult Q).ranksAtEmpty ∨
      ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x := by simp
  have hsub : ∀ e ∈ ps, e ∈ ps := fun e he => he
  have := h_main ps none [] (⟨[], [], []⟩ : PruneWalkResult Q) hheld hheld_mem hsub htr hac r hr
  rcases this with h | ⟨e, heq, hrfl⟩ | hne
  · left; exact h
  · cases heq
  · right; exact hne

/-- **Frozen-zone structural fact:** Any rank `r` in the surviving slice with
    `r < domRank` must come from a non-empty entry of `ps` (not from empty
    consolidation). Reason: if `r ∈ ranksAtEmpty` then `r` is green
    (`green_iff_in_slice_and_ranksAt_empty`), so `domRank ≤ r`
    (`domRank_le_of_green`), contradicting `r < domRank`. Hence the frozen zone
    (ranks `< domRank`) survives only via non-empty entries. -/
lemma surviving_rank_below_domRank_from_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr_slice : r ∈ (prune ps).slice.map (·.r))
    (hr_lt : r < (prune ps).domRank) :
    ∃ e ∈ ps, e.s.Nonempty ∧ e.r = r := by
  have htrack := consolidated_rank_tracking ps r hr_slice
  rcases htrack with h_empty | h_nonempty
  · exfalso
    have h_green : r ∈ (prune ps).green :=
      (green_iff_in_slice_and_ranksAtEmpty ps r).mpr ⟨hr_slice, h_empty⟩
    have hdom := domRank_le_of_green ps r h_green
    omega
  · exact h_nonempty

/-- **Origin of a low pruned rank (B3-consumable):** a pruned-slice rank `r`
    below the dominating rank `k` is either an old right-child rank (equal to
    `(c.rank p : ℕ)` for some position) or a fresh left-child rank
    (`≥ poolSize`).  NO `k ≤ poolSize` hypothesis — the disjunction is what
    survives in the small-arity regime (a fresh LC block cannot consolidate
    below its fresh value without a smaller surviving empty rank, i.e. green
    below `k`). -/
lemma pruned_lt_domRank_origin {poolSize : ℕ}
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (r : ℕ) (hr_mem : r ∈ (prune (step nba c x)).slice.map (·.r)) (hrk : r < k) :
    (∃ p : Fin c.arity, r = (c.rank p : ℕ)) ∨ poolSize ≤ r := by
  have hr_dom : r < (prune (step nba c x)).domRank := hrk.trans_le hdom
  obtain ⟨e, he_mem, he_ne, he_r⟩ :=
    surviving_rank_below_domRank_from_nonempty (step nba c x) r hr_mem hr_dom
  rcases step_entry_shape nba c x e he_mem with ⟨p, hp⟩ | ⟨p, hp⟩
  · right
    have hr_fresh : e.r = poolSize + (p : ℕ) := by rw [hp]
    omega
  · left
    exact ⟨p, by rw [← he_r, hp]⟩

/-- **Consolidated rank less than original implies in ranksAtEmpty:**
    If a non-empty entry `e` with rank `e.r` survives prune with a DIFFERENT
    consolidated rank `r < e.r`, then `r ∈ ranksAtEmpty` (it came from a
    trailing empty through `min(e.r :: trailing)`).

    This is the key fact for Case B of `step3_4_combined`: if the left child's
    fresh rank is `poolSize + m` but the consolidated rank `r < poolSize + m`,
    then `r` came from trailing → `r ∈ ranksAtEmpty` → `r` is green. -/
lemma consolidated_lt_original_in_ranksAtEmpty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (_he : e ∈ ps) (_hne : e.s.Nonempty)
    (hunique : ∀ e' ∈ ps, e'.s = e.s → e'.r = e.r)
    (r : ℕ) (hr : ∃ e' ∈ (prune ps).slice, e'.s = e.s ∧ e'.r = r) (hr_ne : r ≠ e.r) :
    r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := by
  -- Prove by induction: for any pruneWalk call, if an entry in the output's
  -- sliceRev has .s = e.s, then its rank is either e.r or in ranksAtEmpty.
  -- This tracks .s through the held-entry chain.
  have h_s_track : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      (∀ e' ∈ ac.sliceRev, e'.s = e.s → e'.r = e.r ∨ e'.r ∈ ac.ranksAtEmpty) →
      (∀ e'' : PreEntry Q, held = some e'' → e''.s = e.s → e''.r = e.r) →
      (∀ x ∈ tr, x ∈ ac.ranksAtEmpty) →
      (∀ e' ∈ l, e' ∈ ps) →
      ∀ e' ∈ (pruneWalk l held tr ac).sliceRev,
        e'.s = e.s → e'.r = e.r ∨ e'.r ∈ (pruneWalk l held tr ac).ranksAtEmpty := by
    intro l held tr ac hac hheld htr hsub
    induction l generalizing held tr ac with
    | nil =>
      intro e' he' hs'
      simp only [pruneWalk] at he'
      cases held with
      | none =>
        -- output = ac, e' ∈ ac.sliceRev
        exact hac e' he' hs'
      | some h =>
        -- output = {ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev}
        simp only [List.mem_cons] at he'
        rcases he' with rfl | htail
        · -- e' = ⟨h.s, (h.r :: tr).minD h.r⟩, e'.s = h.s = e.s
          -- e'.r = (h.r :: tr).minD h.r
          -- hheld: h.s = e.s → h.r = e.r
          have hh : h.r = e.r := hheld h rfl hs'
          by_cases heq : h.r = (h.r :: tr).minD h.r
          · -- e'.r = (h.r :: tr).minD h.r = h.r = e.r
            left; exact heq.symm.trans hh
          · -- e'.r ≠ h.r → e'.r ∈ tr → e'.r ∈ ac.ranksAtEmpty
            have h_in_tr : (h.r :: tr).minD h.r ∈ tr :=
              List.minD_cons_neq_mem tr rfl (fun h' => heq h'.symm)
            right
            have := htr _ h_in_tr
            simp only [pruneWalk]
            exact this
        · -- e' ∈ ac.sliceRev
          exact hac e' htail hs'
    | cons hd tl ih =>
      intro e' he' hs'
      simp only [pruneWalk] at he' ⊢
      by_cases hhd : hd.s.Nonempty
      · simp only [ ↓ite_eq_left hhd] at he' ⊢
        cases held with
        | none =>
          -- hd non-empty, held = none: hold hd, recurse
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          have hac' : ∀ e'' ∈ ac.sliceRev, e''.s = e.s →
              e''.r = e.r ∨ e''.r ∈ ac.ranksAtEmpty := hac
          have hheldE : ∀ e'', some hd = some e'' → e''.s = e.s → e''.r = e.r := by
            intro e'' heq hs''
            injection heq with heq; subst heq
            exact hunique hd (hsub hd (by simp : hd ∈ hd :: tl)) hs''
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
            hac' hheldE htr' (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) e' he' hs'
        | some h =>
          -- hd non-empty, held = some h: emit h, hold hd
          have hheldE : ∀ e'', some hd = some e'' → e''.s = e.s → e''.r = e.r := by
            intro e'' heq hs''
            injection heq with heq; subst heq
            exact hunique hd (hsub hd (by simp : hd ∈ hd :: tl)) hs''
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          let new_rank := (h.r :: tr).minD h.r
          have hac' : ∀ e'' ∈ (⟨h.s, new_rank⟩ :: ac.sliceRev),
              e''.s = e.s → e''.r = e.r ∨ e''.r ∈ ac.ranksAtEmpty := by
            intro e'' he'' hs''
            simp only [List.mem_cons] at he''
            rcases he'' with rfl | htail
            · -- e'' = ⟨h.s, new_rank⟩, e''.s = h.s = e.s
              have hh : h.r = e.r := hheld h rfl hs''
              by_cases heq : h.r = new_rank
              · left; exact heq.symm.trans hh
              · have h_in_tr : new_rank ∈ tr :=
                  List.minD_cons_neq_mem tr rfl (fun h' => heq h'.symm)
                right; exact htr _ h_in_tr
            · exact hac e'' htail hs''
          exact ih (some hd) []
            { ac with sliceRev := ⟨h.s, new_rank⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            hac' hheldE htr' (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) e' he' hs'
      · simp only [ ↓ite_eq_right hhd] at he' ⊢
        -- hd empty: add to trailing and ranksAtEmpty
        have htr' : ∀ (x : ℕ), x ∈ (hd.r :: tr) → x ∈ (hd.r :: ac.ranksAtEmpty) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htr_x
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htr x htr_x)
        have hac' : ∀ e'' ∈ ac.sliceRev, e''.s = e.s →
            e''.r = e.r ∨ e''.r ∈ (hd.r :: ac.ranksAtEmpty) := by
          intro e'' he'' hs''
          rcases hac e'' he'' hs'' with h | h
          · left; exact h
          · right; exact List.mem_cons_of_mem _ h
        exact ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat }
          hac' hheld htr' (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) e' he' hs'
  -- Apply to initial configuration
  have htr_init : ∀ (x : ℕ), x ∈ ([] : List ℕ) →
      x ∈ (⟨[], [], []⟩ : PruneWalkResult Q).ranksAtEmpty := by simp
  have hac_init : ∀ e' ∈ ([] : List (PreEntry Q)), e'.s = e.s →
      e'.r = e.r ∨ e'.r ∈ (⟨[], [], []⟩ : PruneWalkResult Q).ranksAtEmpty := by simp
  have hheld_init : ∀ (e'' : PreEntry Q), (none : Option (PreEntry Q)) = some e'' →
      e''.s = e.s → e''.r = e.r := by simp
  obtain ⟨e_surv, h_surv_mem, h_surv_s, h_surv_r⟩ := hr
  have h_slice : (prune ps).slice =
      (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  rw [h_slice, List.mem_reverse] at h_surv_mem
  have hsub_init : ∀ e' ∈ ps, e' ∈ ps := fun e' he' => he'
  have h_track := h_s_track ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)
    hac_init hheld_init htr_init hsub_init e_surv h_surv_mem h_surv_s
  rw [h_surv_r] at h_track
  rcases h_track with h_eq | h_in_empty
  · -- r = e.r, contradicting hr_ne
    exact absurd h_eq hr_ne
  · -- r ∈ ranksAtEmpty
    exact h_in_empty

/-- A rank recorded at an empty position comes from an EMPTY entry. -/
lemma exists_empty_of_mem_ranksAtEmpty (ps : PreSlice Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty) :
    ∃ e ∈ ps, e.r = r ∧ ¬ e.s.Nonempty := by
  have key : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q), r ∈ (pruneWalk l held tr ac).ranksAtEmpty →
      r ∈ ac.ranksAtEmpty ∨ ∃ e ∈ l, e.r = r ∧ ¬ e.s.Nonempty := by
    intro l held tr ac
    induction l generalizing held tr ac with
    | nil =>
      simp only [pruneWalk]
      cases held with
      | none => intro h'; exact Or.inl h'
      | some e => intro h'; exact Or.inl h'
    | cons hd tl ih =>
      by_cases hhd : hd.s.Nonempty
      · simp only [pruneWalk, ite_eq_left hhd]
        cases held with
        | none =>
          intro hr'
          rcases ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } hr' with
            hmem | ⟨e, hem, her, hne⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, her, hne⟩
        | some h =>
          intro hr'
          rcases ih (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                      imgAlphaHat := hd.r :: ac.imgAlphaHat } hr' with
            hmem | ⟨e, hem, her, hne⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, her, hne⟩
      · simp only [pruneWalk, ite_eq_right hhd]
        intro hr'
        rcases ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                    imgAlphaHat := hd.r :: ac.imgAlphaHat } hr' with
          hmem | ⟨e, hem, her, hne⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Or.inr ⟨hd, List.mem_cons_self, rfl, hhd⟩
          · exact Or.inl hmem'
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, her, hne⟩
  rcases key ps none [] ⟨[], [], []⟩ hr with hmem | hex
  · simp at hmem
  · exact hex

/-- A non-empty entry of a pre-slice with distinct ranks is not green (green
    requires an empty entry of the same rank, unique by distinctness). -/
lemma not_green_of_nonempty_entry (ps : PreSlice Q) (e : PreEntry Q)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (he : e ∈ ps) (hne : e.s.Nonempty) (hnd : (ps.map (·.r)).Nodup) {r : ℕ} (hr : e.r = r) :
    r ∉ (prune ps).green := by
  intro hgreen
  have hrae : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
    (green_iff_in_slice_and_ranksAtEmpty ps r).mp hgreen |>.2
  obtain ⟨e', he', he'r, hemp⟩ := exists_empty_of_mem_ranksAtEmpty ps hrae
  have her : e'.r = e.r := by rw [he'r, hr]
  obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp he'
  obtain ⟨b, hb, hrb⟩ := List.mem_iff_getElem.mp he
  have hab : a = b := by
    by_contra hne'
    have hpw : (ps.map (·.r)).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hnd
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have h := List.pairwise_iff_getElem.mp hpw a b
        (by rw [List.length_map]; exact ha) (by rw [List.length_map]; exact hb) hlt
      rw [List.getElem_map, List.getElem_map, hea, hrb] at h
      exact h her
    · have h := List.pairwise_iff_getElem.mp hpw b a
        (by rw [List.length_map]; exact hb) (by rw [List.length_map]; exact ha) hgt
      rw [List.getElem_map, List.getElem_map, hrb, hea] at h
      exact h her.symm
  have hee : e' = e := by
    rw [← hea, ← hrb]
    subst hab
    rfl
  exact hemp (by rw [hee]; exact hne)

end classical

end LeanNbadet.Determinize
