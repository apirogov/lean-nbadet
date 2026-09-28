import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.Normalize
import Cslib.Computability.Automata.NA.Basic

/-!
# Pipeline invariants: prune survival/absorption, non-emptiness, order
preservation, the G-phase helpers, and the σ seam floors.

Extracted from `Pipeline.lean` (the WP-R split).  No statement changes —
pure moves; see PLAN.md § WP-R for the module map.
-/

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-! ## Pre-slice → Component (closing the loop) + pipeline invariants -/

/-! ### Pipeline invariants: non-emptiness (used by `preSliceToComponent`) -/

section classical
attribute [local instance] Classical.propDecidable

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
    · simp only [↓if_pos he] at hentry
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
    · simp only [↓if_neg he] at hentry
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
  -- Helper: pruneWalk preserves elements already in acc.sliceRev
  have h_preserve : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q) (x : PreEntry Q),
      x ∈ ac.sliceRev → x ∈ (pruneWalk l held tr ac).sliceRev := by
    intro l held tr ac x hx
    induction l generalizing held tr ac with
    | nil =>
      simp only [pruneWalk]
      cases held with
      | none => exact hx
      | some e =>
        simp only [List.mem_cons]
        exact Or.inr hx
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        cases held with
        | none =>
          exact ih (some hd) []
            { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
        | some h =>
          exact ih (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            (by simp only [List.mem_cons]; exact Or.inr hx)
      · simp only [↓if_neg hhd]
        exact ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
  -- Helper: held non-empty entries are emitted
  have h_held : ∀ (l : PreSlice Q) (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q),
      h.s.Nonempty → ∃ e' ∈ (pruneWalk l (some h) tr ac).sliceRev, e'.s = h.s := by
    intro l h tr ac hne
    induction l generalizing h tr ac with
    | nil =>
      simp only [pruneWalk]
      refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, ?_, rfl⟩
      exact List.mem_cons_self
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, ?_, rfl⟩
        exact h_preserve tl (some hd) []
          { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat }
          ⟨h.s, (h.r :: tr).minD h.r⟩ (by exact List.mem_cons_self)
      · simp only [↓if_neg hhd]
        let ac' := { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
        exact ih h (hd.r :: tr) ac' hne
  
  -- Main: any non-empty entry in ps is emitted
  have h_main : ∀ (ps : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) (t : PreEntry Q),
      t ∈ ps → t.s.Nonempty → ∃ e' ∈ (pruneWalk ps held tr ac).sliceRev, e'.s = t.s := by
    intro ps
    induction ps with
    | nil =>
      intro held tr ac t ht hne
      simp at ht
    | cons hd tl ih =>
      intro held tr ac t ht hne
      simp only [List.mem_cons] at ht
      rcases ht with (rfl | htl)
      · -- t = hd, so hd is now t
        simp only [pruneWalk]
        by_cases hhd : t.s.Nonempty
        · simp only [↓if_pos hhd]
          cases held with
          | none =>
            exact h_held tl t [] { ac with imgAlphaHat := t.r :: ac.imgAlphaHat } hne
          | some h =>
            let ac' := { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := t.r :: ac.imgAlphaHat }
            exact h_held tl t [] ac' hhd
        · contradiction
      · -- t ∈ tl
        simp only [pruneWalk]
        by_cases hhd : hd.s.Nonempty
        · simp only [↓if_pos hhd]
          cases held with
          | none =>
            let ac' := { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
            exact ih (some hd) [] ac' t htl hne
          | some h =>
            let ac' := { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat }
            exact ih (some hd) [] ac' t htl hne
        · simp only [↓if_neg hhd]
          let ac' := { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
          exact ih held (hd.r :: tr) ac' t htl hne
  
  -- Apply to our case
  have : ∃ e' ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev, e'.s = e.s :=
    h_main ps none [] ⟨[], [], []⟩ e he hne
  obtain ⟨e', he', he'_eq⟩ := this
  refine ⟨e', ?_, he'_eq⟩
  simp only [prune]
  rw [List.mem_reverse]
  exact he'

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
      x ∈ ac.sliceRev → x ∈ (pruneWalk l held tr ac).sliceRev := by
    intro l held tr ac x hx
    induction l generalizing held tr ac with
    | nil =>
      simp only [pruneWalk]
      cases held with
      | none => exact hx
      | some e =>
        simp only [List.mem_cons]
        exact Or.inr hx
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        cases held with
        | none =>
          exact ih (some hd) []
            { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
        | some h =>
          exact ih (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            (by simp only [List.mem_cons]; exact Or.inr hx)
      · simp only [↓if_neg hhd]
        exact ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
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
      · simp only [↓if_pos hhd]
        exact ⟨⟨h.s, (h.r :: tr).minD h.r⟩,
          h_preserve tl (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            ⟨h.s, (h.r :: tr).minD h.r⟩ List.mem_cons_self,
          rfl, List.minD_cons_le h.r h.r tr⟩
      · simp only [↓if_neg hhd]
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
        · simp only [↓if_pos hhd]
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
        · simp only [↓if_pos hhd]
          cases held with
          | none =>
            exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
              t htl hne
          | some h =>
            exact ih (some hd) []
              { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                         imgAlphaHat := hd.r :: ac.imgAlphaHat } t htl hne
        · simp only [↓if_neg hhd]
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
  -- Cons structure of the drops at `i` and `j`.
  obtain ⟨t, hdropi⟩ : ∃ t, ps.drop i = h :: t := by
    have hd0 : (ps.drop i)[0]? = some h := by rw [List.getElem?_drop]; simpa using hi
    cases hd : ps.drop i with
    | nil => rw [hd] at hd0; simp at hd0
    | cons a t =>
      rw [hd] at hd0
      simp only [List.getElem?_cons_zero] at hd0
      injection hd0 with h1
      subst h1
      exact ⟨t, rfl⟩
  have hti : t = ps.drop (i + 1) := by
    show (h :: t).drop 1 = ps.drop (i + 1)
    rw [← hdropi, List.drop_drop]
  obtain ⟨t₀, hdropj⟩ : ∃ t₀, ps.drop j = e :: t₀ := by
    have hd0 : (ps.drop j)[0]? = some e := by rw [List.getElem?_drop]; simpa using hj
    cases hd : ps.drop j with
    | nil => rw [hd] at hd0; simp at hd0
    | cons a t₀ =>
      rw [hd] at hd0
      simp only [List.getElem?_cons_zero] at hd0
      injection hd0 with h1
      subst h1
      exact ⟨t₀, rfl⟩
  have htj : t₀ = ps.drop (j + 1) := by
    show (e :: t₀).drop 1 = ps.drop (j + 1)
    rw [← hdropj, List.drop_drop]
  -- The window between `h` and `e` is all-empty.
  have hmid : ∀ x ∈ (ps.drop (i + 1)).take (j - i - 1), ¬ x.s.Nonempty := by
    intro x hx
    obtain ⟨k, hk, hget⟩ := List.mem_take_iff_getElem.mp hx
    have hklen : k < (ps.drop (i + 1)).length := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
    have hlen : (ps.drop (i + 1)).length = ps.length - (i + 1) := by simp
    rw [List.getElem_drop] at hget
    refine hwin (i + 1 + k) (by omega) (by omega) x ?_
    rw [List.getElem?_eq_getElem (by omega)]
    rw [hget]
  -- Reach the held state: walking over any prefix, the entry `h` becomes held
  -- with an empty trailing list, then the mid-empties and `e` accumulate into
  -- the trailing list, putting `e.r` into it.
  have reach : ∀ (mid : PreSlice Q), (∀ x ∈ mid, ¬ x.s.Nonempty) →
      ∀ (tr : List ℕ) (ac : PruneWalkResult Q),
      ∃ e' ∈ (pruneWalk (mid ++ e :: ps.drop (j + 1)) (some h) tr ac).sliceRev,
        e'.s = h.s ∧ e'.r ≤ e.r := by
    intro mid
    induction mid with
    | nil =>
      intro _ tr ac
      simp only [List.nil_append, pruneWalk]
      simp only [↓if_neg he_empty]
      exact pruneWalk_held_survives_rank_le_trailing (ps.drop (j + 1)) h (e.r :: tr)
        { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty,
                   imgAlphaHat := e.r :: ac.imgAlphaHat } hne e.r List.mem_cons_self
    | cons m₀ m' ih =>
      intro hmid tr ac
      simp only [List.cons_append, pruneWalk]
      simp only [↓if_neg (hmid m₀ List.mem_cons_self)]
      exact ih (fun x hx => hmid x (List.mem_cons_of_mem _ hx)) (m₀.r :: tr)
        { ac with ranksAtEmpty := m₀.r :: ac.ranksAtEmpty,
                   imgAlphaHat := m₀.r :: ac.imgAlphaHat }
  have thru : ∀ (pre : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      ∃ e' ∈ (pruneWalk
        (pre ++ h :: ((ps.drop (i + 1)).take (j - i - 1) ++ e :: ps.drop (j + 1)))
        held tr ac).sliceRev, e'.s = h.s ∧ e'.r ≤ e.r := by
    intro pre
    induction pre with
    | nil =>
      intro held tr ac
      simp only [List.nil_append, pruneWalk]
      simp only [↓if_pos hne]
      cases held with
      | none =>
        exact reach _ hmid [] { ac with imgAlphaHat := h.r :: ac.imgAlphaHat }
      | some h₀ =>
        exact reach _ hmid []
          { ac with sliceRev := ⟨h₀.s, (h₀.r :: tr).minD h₀.r⟩ :: ac.sliceRev,
                     imgAlphaHat := h.r :: ac.imgAlphaHat }
    | cons hd tl ih =>
      intro held tr ac
      simp only [List.cons_append, pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        cases held with
        | none =>
          exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
        | some h₀ =>
          exact ih (some hd) []
            { ac with sliceRev := ⟨h₀.s, (h₀.r :: tr).minD h₀.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
      · simp only [↓if_neg hhd]
        exact ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat }
  -- Assemble the split of `ps`.
  have h3 : (ps.drop (i + 1)).drop (j - i - 1) = ps.drop j := by
    rw [List.drop_drop]
    congr 1
    omega
  have hsplit : ps = ps.take i ++ h
      :: ((ps.drop (i + 1)).take (j - i - 1) ++ e :: ps.drop (j + 1)) := by
    calc ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
      _ = ps.take i ++ h :: t := by rw [hdropi]
      _ = ps.take i ++ h :: ps.drop (i + 1) := by rw [hti]
      _ = ps.take i ++ h :: ((ps.drop (i + 1)).take (j - i - 1)
            ++ (ps.drop (i + 1)).drop (j - i - 1)) := by rw [List.take_append_drop]
      _ = ps.take i ++ h :: ((ps.drop (i + 1)).take (j - i - 1) ++ ps.drop j) := by rw [h3]
      _ = ps.take i ++ h :: ((ps.drop (i + 1)).take (j - i - 1)
            ++ e :: ps.drop (j + 1)) := by rw [hdropj, htj]
  obtain ⟨e', he'mem, he's, he'r⟩ := thru (ps.take i) none [] ⟨[], [], []⟩
  refine ⟨e', ?_, he's, he'r⟩
  simp only [prune]
  rw [hsplit, List.mem_reverse]
  exact he'mem

lemma domRank_le_of_green (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).green) :
    (prune ps).domRank ≤ r := by
  simp only [prune] at hr ⊢
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set slice := w.sliceRev.reverse with hslice
  set imgAlphaTilde := slice.map (·.r) with himg
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde) with hR
  set A := G ++ R with hA
  set k := A.minD (2 * Fintype.card Q + 1) with hk
  rw [Set.mem_setOf_eq] at hr
  have hGA : r ∈ A := List.mem_append_left _ hr
  rw [hk]
  exact List.minD_le_of_mem _ A r hGA

/-- **Dominating rank is at most any red rank:** If `r` is red
    (i.e. `r ∈ R`), then `domRank = minD (2|Q|+1) (G ++ R) ≤ r`, since `r ∈ R → r ∈ G ++ R`
    and the minimum is at most every element. -/
lemma domRank_le_of_red (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).red) :
    (prune ps).domRank ≤ r := by
  simp only [prune] at hr ⊢
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set slice := w.sliceRev.reverse with hslice
  set imgAlphaTilde := slice.map (·.r) with himg
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde) with hR
  set A := G ++ R with hA
  set k := A.minD (2 * Fintype.card Q + 1) with hk
  rw [Set.mem_setOf_eq] at hr
  have hRA : r ∈ A := List.mem_append_right _ hr
  rw [hk]
  exact List.minD_le_of_mem _ A r hRA

/-- **Red ranks are exactly the `img(α̂)` ranks that did not survive. -/
lemma red_iff (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) :
    r ∈ (prune ps).red ↔
      r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat ∧
      r ∉ (prune ps).slice.map (·.r) := by
  simp only [prune]
  constructor
  · intro h
    simp only [Set.mem_setOf_eq] at h
    rw [List.mem_filter] at h
    exact ⟨h.1, by simpa using h.2⟩
  · intro ⟨h1, h2⟩
    simp only [Set.mem_setOf_eq]
    rw [List.mem_filter]
    exact ⟨h1, by simpa using h2⟩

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
    · rw [if_pos hhd]
      cases held with
      | none =>
        have := ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
        intro x hx
        exact this (List.mem_cons_of_mem _ hx)
      | some h =>
        have := ih (some hd) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat }
        intro x hx
        exact this (List.mem_cons_of_mem _ hx)
    · rw [if_neg hhd]
      have := ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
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
    · rw [if_pos hhd]
      cases held with
      | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
      | some h => exact ih (some hd) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat }
    · rw [if_neg hhd]
      have := ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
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
        · rw [if_pos hhd]
          cases held with
          | none =>
            exact imgAlphaHat_subset_pruneWalk tl (some e) [] _ List.mem_cons_self
          | some hh =>
            exact imgAlphaHat_subset_pruneWalk tl (some e) [] _ List.mem_cons_self
        · rw [if_neg hhd]
          exact imgAlphaHat_subset_pruneWalk tl held (e.r :: tr) _ List.mem_cons_self
      · by_cases hhd : hd.s.Nonempty
        · rw [if_pos hhd]
          cases held with
          | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
          | some hh => exact ih (some hd) [] { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
        · rw [if_neg hhd]
          exact ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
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
      · rw [if_pos hhd]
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
          have h' := ih (some hd) [] { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat }
          intro hr'
          rcases h' hr' with hmem | hex
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩
            · exact Or.inl hmem'
          · obtain ⟨e, hem, hrr⟩ := hex
            exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, hrr⟩
      · rw [if_neg hhd]
        have h' := ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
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
      · rw [if_neg hne]
        exact ranksAtEmpty_subset_pruneWalk tl held (e.r :: tr) _ List.mem_cons_self
      · by_cases hhd : hd.s.Nonempty
        · rw [if_pos hhd]
          cases held with
          | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
          | some hh => exact ih (some hd) [] { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
        · rw [if_neg hhd]
          exact ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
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
      · simp only [pruneWalk, ↓if_pos hhd] at hx ⊢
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
      · simp only [pruneWalk, ↓if_neg hhd] at hx ⊢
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
      · simp only [ ↓if_pos hhd] at he' ⊢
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
      · simp only [ ↓if_neg hhd] at he' ⊢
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
private lemma pruneWalk_union_backward :
    ∀ (ps : PreSlice Q) (held : Option (PreEntry Q)) (trailing : List ℕ)
      (acc : PruneWalkResult Q),
    q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
      ((match held with | none => (∅ : Set Q) | some e => e.s) ∪
        (⋃ e ∈ ps, if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) →
    q ∈ (⋃ e ∈ (pruneWalk ps held trailing acc).sliceRev, (e : PreEntry Q).s) := by
  intro ps
  induction ps with
  | nil =>
    intro held trailing acc hq
    -- pruneWalk [] held trailing acc structurally depends on held:
    --   held = none → result = acc
    --   held = some e → result = {acc with sliceRev := ⟨e.s, _⟩ :: acc.sliceRev}
    -- Case on held to make the goal concrete, then destructure hq.
    cases held with
    | none =>
      -- hq: q ∈ ⋃ acc.s ∪ (∅ ∪ (⋃ [] if-non-empty .s))
      -- goal: q ∈ ⋃ acc.sliceRev .s
      -- Trivially: q ∈ ⋃ acc.s (from hq after destructuring the union)
      simp only [pruneWalk]
      have h3 : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∨
                  False ∨
                  (q ∈ ⋃ e ∈ [], if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q)) := by
        simpa [Set.mem_union] using hq
      rcases h3 with hacc | hnone | hrest
      · exact hacc
      · exact absurd hnone (by simp)
      · -- q ∈ ⋃ [] .s — impossible (empty list of entries).
        simp only [Set.mem_iUnion] at hrest
        obtain ⟨e', he'mem, hq''⟩ := hrest
        exact absurd he'mem (by simp)
    | some e =>
      -- hq: q ∈ ⋃ acc.s ∪ (e.s ∪ (⋃ [] if-non-empty .s))
      -- goal: q ∈ ⋃ (⟨e.s, newRank⟩ :: acc.sliceRev) .s
      simp only [pruneWalk, Set.mem_iUnion]
      have h3 : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∨
                  (q ∈ e.s) ∨
                  (q ∈ ⋃ e ∈ [], if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q)) := by
        simpa [Set.mem_union] using hq
      rcases h3 with hacc | hheld | hrest
      · -- q ∈ ⋃ acc.sliceRev .s → q ∈ ⋃ (⟨e.s,_⟩ :: acc.sliceRev) .s
        -- (the cons grows the union; q still in via acc.sliceRev membership)
        simp only [Set.mem_iUnion] at hacc ⊢
        obtain ⟨e', he'mem, hq'⟩ := hacc
        refine ⟨e', ?_, hq'⟩
        rw [List.mem_cons]
        exact Or.inr he'mem
      · -- q ∈ e.s → q ∈ ⋃ (⟨e.s,_⟩ :: acc.sliceRev) .s via the head element
        -- The goal after `simp only [pruneWalk, Set.mem_iUnion]` is:
        -- ∃ e', e' ∈ ⟨e.s,_⟩ :: acc.sliceRev ∧ q ∈ e'.s
        -- Provide the head element ⟨e.s, newRank⟩ itself.
        exact ⟨⟨e.s, (e.r :: trailing).minD e.r⟩, List.mem_cons_self, hheld⟩
      · -- q ∈ ⋃ [] .s — impossible (empty list of entries).
        simp only [Set.mem_iUnion] at hrest
        obtain ⟨e', he'mem, hq''⟩ := hrest
        exact absurd he'mem (by simp)
  | cons e rest ih =>
    intro held trailing acc hq
    by_cases he : e.s.Nonempty
    · -- e.s non-empty
      -- After simp only [pruneWalk, if_pos he], the goal reduces to:
      --   q ∈ (⋃ e ∈ (pruneWalk rest held' [] acc').sliceRev, e.s)
      -- where held' and acc' depend on the previous held.
      cases held with
      | none =>
        -- Branch: hold e, recurse with held' = some e, trailing' = [],
        -- acc' := {acc with img += e.r} (sliceRev unchanged).
        -- hq (input): q ∈ ⋃ acc.s ∪ (∅ ∪ (⋃ (e::rest) if non-empty .s))
        -- Goal: q ∈ ⋃ (pruneWalk rest (some e) [] {acc with img += e.r}).sliceRev .s
        -- ih (some e) [] {acc with img += e.r} : q ∈ ⋃ acc.s ∪ e.s ∪ (⋃ rest ...) →
        --                                          q ∈ ⋃ result .s
        -- We need to massage hq to the ih precondition:
        --   hq' : q ∈ ⋃ acc.s ∪ (e.s ∪ (⋃ rest if non-empty .s))
        -- Since he : e.s.Nonempty, the (e::rest) if-non-empty union = e.s ∪ (⋃ rest ...)
        have hq' : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
                    (e.s ∪ (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          have h := hq
          simp only [Set.mem_union] at h
          rcases h with hacc | hBC
          · exact Or.inl hacc
          · rcases hBC with hnone | hrest
            · exact absurd hnone (Set.mem_empty_iff_false q).mp
            · -- hrest : q ∈ (⋃ e' ∈ e :: rest, if e'.s.Nonempty then e'.s else ∅)
              -- Since he : e.s.Nonempty, this is q ∈ e.s ∪ (⋃ rest ...)
              rw [Set.mem_iUnion] at hrest
              obtain ⟨e', hrest⟩ := hrest
              rw [Set.mem_iUnion] at hrest
              obtain ⟨he'mem, hq''⟩ := hrest
              rw [List.mem_cons] at he'mem
              rcases he'mem with rfl | hrest'
              · -- e' = e, hq'' : q ∈ if e.s.Nonempty then e.s else ∅; he reduces to e.s
                simp only [if_pos he] at hq''
                exact Or.inr (Or.inl hq'')
              · exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, if_pos he]
        exact ih (some e) []
          { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
          hq'
      | some h =>
        -- Branch: emit ⟨h.s, newRank⟩ into acc, switch to holding e, trailing := [].
        -- After: acc'.sliceRev = ⟨h.s, _⟩ :: acc.sliceRev; held' = some e.
        -- ⋃ acc'.s = h.s ∪ ⋃ acc.s.
        -- ih needs: q ∈ (⋃ (⟨h.s,_⟩::acc.sliceRev) .s) ∪ (e.s ∪ (⋃ rest ...))
        -- hq: q ∈ ⋃ acc.s ∪ (h.s ∪ (⋃ (e::rest) if non-empty .s))
        --   = q ∈ ⋃ acc.s ∪ (h.s ∪ (e.s ∪ ⋃ rest ...))  [since e.s non-empty]
        have hq' : q ∈ (⋃ e ∈ ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                        (e : PreEntry Q).s) ∪
                    (e.s ∪ (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          rw [Set.mem_union, Set.mem_union] at hq
          rcases hq with hacc | hheld | hrest
          · -- q ∈ ⋃ acc.sliceRev .s → q ∈ ⋃ (⟨h.s,_⟩::acc.sliceRev) .s
            -- The new head entry ⟨h.s,_⟩.s = h.s, so the union only grew; q still in via acc.
            rw [Set.mem_iUnion] at hacc
            obtain ⟨e', hacc⟩ := hacc
            rw [Set.mem_iUnion] at hacc
            obtain ⟨he'mem, hq''⟩ := hacc
            -- Goal: q ∈ (⋃ e ∈ ⟨h.s,_⟩ :: acc.sliceRev, e.s) ∪ ...
            -- Provide the Or.inl (first component).
            refine Or.inl ?_
            simp only [Set.mem_iUnion]
            exact ⟨e', List.mem_cons_of_mem _ he'mem, hq''⟩
          · -- q ∈ h.s → q ∈ ⋃ (⟨h.s,_⟩::acc.sliceRev) .s via the new head entry
            refine Or.inl ?_
            simp only [Set.mem_iUnion]
            exact ⟨⟨h.s, (h.r :: trailing).minD h.r⟩, List.mem_cons_self, hheld⟩
          · -- q ∈ ⋃ (e::rest) if non-empty .s = q ∈ e.s ∪ (⋃ rest ...)  [since e.s non-empty]
            rw [Set.mem_iUnion] at hrest
            obtain ⟨e', hrest⟩ := hrest
            rw [Set.mem_iUnion] at hrest
            obtain ⟨he'mem, hq''⟩ := hrest
            rw [List.mem_cons] at he'mem
            rcases he'mem with rfl | hrest'
            · -- e' = e, q ∈ if e.s.Nonempty then e.s else ∅; he reduces to e.s
              simp only [if_pos he] at hq''
              exact Or.inr (Or.inl hq'')
            · -- e' ∈ rest, q ∈ if e'.s.Nonempty then e'.s else ∅
              exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, if_pos he]
        exact ih (some e) []
          { acc with sliceRev    := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                      imgAlphaHat := e.r :: acc.imgAlphaHat }
          hq'
    · -- e.s empty: held/trailing/acc.sliceRev unchanged
      -- Branch: recurse with held, trailing growing, acc.sliceRev unchanged
      -- ih needs: q ∈ ⋃ acc.s ∪ (held.s ∪ (⋃ rest if non-empty .s))
      -- hq: q ∈ ⋃ acc.s ∪ (held.s ∪ (⋃ (e::rest) if non-empty .s))
      --   = q ∈ ⋃ acc.s ∪ (held.s ∪ (⋃ rest ...))  [since e.s empty, contributes ∅]
      -- Case split on held to make the goal concrete (avoid match-elaboration issues).
      cases held with
      | none =>
        -- ih precondition: q ∈ ⋃ acc.s ∪ (∅ ∪ (⋃ rest if-non-empty .s))
        --                    = q ∈ ⋃ acc.s ∪ (⋃ rest if-non-empty .s)
        have hq' : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
                    ((∅ : Set Q) ∪
                      (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          rw [Set.mem_union, Set.mem_union] at hq
          rcases hq with hacc | hnone | hrest
          · exact Or.inl hacc
          · exact absurd hnone (Set.mem_empty_iff_false q).mp
          · rw [Set.mem_iUnion] at hrest
            obtain ⟨e', hrest⟩ := hrest
            rw [Set.mem_iUnion] at hrest
            obtain ⟨he'mem, hq''⟩ := hrest
            rw [List.mem_cons] at he'mem
            rcases he'mem with rfl | hrest'
            · simp only [if_neg he] at hq''
              exact absurd hq'' (Set.mem_empty_iff_false q).mp
            · exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, if_neg he]
        exact ih none (e.r :: trailing)
          { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat  := e.r :: acc.imgAlphaHat }
          hq'
      | some h =>
        -- ih precondition: q ∈ ⋃ acc.s ∪ (h.s ∪ (⋃ rest if-non-empty .s))
        have hq' : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
                    (h.s ∪ (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          rw [Set.mem_union, Set.mem_union] at hq
          rcases hq with hacc | hheld | hrest
          · exact Or.inl hacc
          · exact Or.inr (Or.inl hheld)
          · rw [Set.mem_iUnion] at hrest
            obtain ⟨e', hrest⟩ := hrest
            rw [Set.mem_iUnion] at hrest
            obtain ⟨he'mem, hq''⟩ := hrest
            rw [List.mem_cons] at he'mem
            rcases he'mem with rfl | hrest'
            · simp only [if_neg he] at hq''
              exact absurd hq'' (Set.mem_empty_iff_false q).mp
            · exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, if_neg he]
        exact ih (some h) (e.r :: trailing)
          { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat  := e.r :: acc.imgAlphaHat }
          hq'

/-- `prune` preserves union of `.s` fields for non-empty entries.

    If `q ∈ e.s` for some `e ∈ ps` (and `q` witnesses non-emptiness), then
    `q` is in some `.s` of the pruned slice, because the entry containing `q`
    is non-empty (witnessed by `q` itself) and survives prune.

    *Thesis meaning (for Anton):* empty sets are dropped by prune, but
    non-empty sets survive. If a state `q` is in some set, that set is
    non-empty, so it survives, and `q` is still in some set of the result.

    *Proof:* `pruneWalk_union_backward` (private lemma above) generalized over
    `held`, `trailing`, `acc`; here we instantiate with `held = none`,
    `trailing = []`, `acc = ⟨[], [], []⟩` (matching `prune`'s definition).
    The input hypothesis `q ∈ ⋃ e ∈ ps, e.s` implies (via the non-emptiness
    witness `q`) that `q ∈ ⋃ e ∈ ps, if e.s.Nonempty then e.s else ∅`, and
    the two other union components are empty by initialization. -/
lemma prune_preserves_union (ps : PreSlice Q)
    [Fintype Q]
    (hq : q ∈ ⋃ e ∈ ps, (e : PreEntry Q).s) :
    q ∈ ⋃ e ∈ (prune ps).slice, (e : PreEntry Q).s := by
  -- Instantiate pruneWalk_union_backward with the initial configuration:
  --   held = none, trailing = [], acc = ⟨[], [], []⟩
  -- pruneWalk ps none [] ⟨[], [], []⟩
  -- Backward lemma: q ∈ ⋃ acc.s ∪ held.s ∪ (⋃ ps if-non-empty-then-s-else-∅) →
  --                 q ∈ ⋃ result.sliceRev .s
  -- With acc = ⟨[], [], []⟩, held = none:
  --   q ∈ ∅ ∪ ∅ ∪ (⋃ ps if non-empty then .s else ∅)
  --   = q ∈ (⋃ ps if non-empty then .s else ∅)
  -- Since q ∈ ⋃ ps .s, there exists e ∈ ps with q ∈ e.s, so e.s.Nonempty
  -- (witnessed by q), hence q is in the "if non-empty then .s else ∅" union.
  have hne : q ∈ (⋃ e ∈ ps, if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q)) := by
    simp only [Set.mem_iUnion] at hq ⊢
    obtain ⟨e, he_ps, hq_e⟩ := hq
    refine ⟨e, he_ps, ?_⟩
    rw [if_pos ⟨q, hq_e⟩]
    exact hq_e
  have hback : q ∈ (⋃ e ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev,
                      (e : PreEntry Q).s) :=
    pruneWalk_union_backward ps none [] ⟨[], [], []⟩
      (Or.inr (Or.inr hne))
  -- (prune ps).slice = (pruneWalk ps none [] ⟨[],[],[]⟩).sliceRev.reverse
  -- iUnion over .reverse = iUnion over original (since order doesn't matter for ⋃).
  -- Use: q ∈ ⋃ e ∈ l, e.s ↔ ∃ e ∈ l, q ∈ e.s (Set.mem_iUnion).
  -- For reverse: e ∈ l.reverse ↔ e ∈ l (List.mem_reverse).
  rw [show (prune ps).slice =
        (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse from rfl]
  simp only [Set.mem_iUnion] at hback
  simp only [Set.mem_iUnion]
  obtain ⟨e, he_rev, hq_e⟩ := hback
  refine ⟨e, ?_, hq_e⟩
  exact List.mem_reverse.mpr he_rev

/-- **Prune preserves low-rank non-empty entries (hmono Gap 2: prune k-cut
    preservation, det:1479–1496).** If a non-empty entry `e` has rank `r` strictly
    below `domRank`, then `e` survives `prune` with its rank UNCHANGED (not
    consolidated to a smaller value).

    *Proof:* By `nonempty_entry_survives_prune_rank_le`, `e` survives with rank
    `≤ r`. If the surviving rank `r'` is strictly less than `r`, then
    `consolidated_lt_original_in_ranksAtEmpty` puts `r'` in `ranksAtEmpty`, hence
    `r'` is green (`green_iff_in_slice_and_ranksAtEmpty`), so `domRank ≤ r'`
    (`domRank_le_of_green`) — contradicting `r' < r < domRank`. So `r' = r`. -/
lemma prune_preserves_low_rank_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) (hne : e.s.Nonempty)
    (hunique : ∀ e' ∈ ps, e'.s = e.s → e'.r = e.r)
    (hr_lt : e.r < (prune ps).domRank) :
    ∃ e' ∈ (prune ps).slice, e'.s = e.s ∧ e'.r = e.r := by
  obtain ⟨e', he'_mem, he'_s, he'_le⟩ :=
    nonempty_entry_survives_prune_rank_le ps e he hne
  by_cases heq : e'.r = e.r
  · exact ⟨e', he'_mem, he'_s, heq⟩
  have h_lt : e'.r < e.r := by omega
  have hr_witness : ∃ e'' ∈ (prune ps).slice, e''.s = e.s ∧ e''.r = e'.r :=
    ⟨e', he'_mem, he'_s, rfl⟩
  have h_in_empty : e'.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
    consolidated_lt_original_in_ranksAtEmpty ps e he hne hunique e'.r hr_witness heq
  have hr_slice : e'.r ∈ (prune ps).slice.map (·.r) := by
    simp only [List.mem_map]
    exact ⟨e', he'_mem, rfl⟩
  have h_green : e'.r ∈ (prune ps).green :=
    (green_iff_in_slice_and_ranksAtEmpty ps e'.r).mpr ⟨hr_slice, h_in_empty⟩
  have hdom := domRank_le_of_green ps e'.r h_green
  omega

/-- **The quiet-values pigeonhole (M4.4c δ-phase, extracted from
    `normalize_rank_ge_of_quiet`):** if every value `v < k` occurs somewhere
    in the slice and the value at `z` is `≥ k`, then at least `k` entries
    have rank strictly below the value at `z`. -/
lemma filter_below_length_ge_of_quiet (s : PreSlice Q)
    [Fintype Q]
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (k : ℕ) (z : ℕ) (hz : z < s.length)
    (hquiet : ∀ v : ℕ, v < k → v ∈ s.map (·.r))
    (hval : k ≤ (s[z]'hz).r) :
    k ≤ (s.filter (fun e => e.r < (s[z]'hz).r)).length := by
  -- the k quiet values sit strictly below the slice value at z
  have h_sub : ∀ v ∈ Finset.range k,
      v ∈ (s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r) := by
    intro v hv
    have hvk : v < k := Finset.mem_range.mp hv
    obtain ⟨e', he'_mem, he'_r⟩ := List.mem_map.mp (hquiet v hvk)
    refine List.mem_map.mpr ⟨e', ?_, he'_r⟩
    refine List.mem_filter.mpr ⟨he'_mem, ?_⟩
    have hltv : e'.r < (s[z]'hz).r := by omega
    rw [decide_eq_true_iff.mpr hltv]
  have hrange : (Finset.range k).card = k := Finset.card_range k
  have hcard : (Finset.range k).card ≤
      ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).toFinset.card := by
    refine Finset.card_le_card ?_
    intro v hv
    exact List.mem_toFinset.mpr (h_sub v hv)
  have hcard2 : ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).toFinset.card
      ≤ ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).length :=
    List.toFinset_card_le _
  have hmaplen : ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).length
      = (s.filter (fun e => e.r < (s[z]'hz).r)).length := by simp
  omega

/-- **The dense-rank floor from the quiet names (M4.4c, the hardened seam-floor
    core — no old-component density anywhere):** in a pre-slice with
    pairwise-distinct ranks, if the value at position `z` is `≥ k` and every
    value `v < k` occurs somewhere in the slice, then the dense-normalized
    rank at `z` is `≥ k` — there are `k` distinct values strictly below. -/
lemma normalize_rank_ge_of_quiet (s : PreSlice Q)
    [Fintype Q]
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_inj : ∀ (a b : ℕ) (ha : a < s.length) (hb : b < s.length), a ≠ b →
      (s[a]'ha).r ≠ (s[b]'hb).r)
    (k : ℕ) (z : ℕ) (hz : z < s.length)
    (hquiet : ∀ v : ℕ, v < k → v ∈ s.map (·.r))
    (hval : k ≤ (s[z]'hz).r) :
    k ≤ ((normalize s)[z]'(by rw [normalize_length]; exact hz)).r := by
  have h_len := filter_below_length_ge_of_quiet s k z hz hquiet hval
  have h_count := normalize_dense_rank_eq_count s h_inj z hz
  rw [h_count]
  exact h_len

/-- **The dense-rank lower bound by the below-count (M4.4c δ-phase, the
    duplicate-tolerant form of `normalize_dense_rank_eq_count`):** the dense
    rank at `i` is at least the number of entries with strictly smaller rank
    (the tie term only adds).  Holds unconditionally — no injectivity. -/
lemma normalize_rank_ge_count (ps : PreSlice Q)
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i : ℕ) (hi : i < ps.length) :
    (ps.filter (fun e' => e'.r < (ps[i]'hi).r)).length ≤
      ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r := by
  simp only [normalize, List.getElem_mapIdx]
  omega

/-- **Filter-length monotonicity under a pointwise implication** (the
    counting primitive for the dense-order mirror). -/
private lemma filter_length_le_of_imp {α : Type*} (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) (l : List α) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a = true
    · have hq : q a = true := h a hp
      simp [hp, hq]
      exact ih
    · by_cases hq : q a = true
      · simp [hp, hq]
        omega
      · simp [hp, hq]
        exact ih

/-- **Filter-length additivity for disjoint predicates** (the counting
    primitive for the dense-order mirror's strict case). -/
private lemma filter_or_length {α : Type*} (p q : α → Bool)
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) (l : List α) :
    (l.filter (fun x => p x || q x)).length
      = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a with
    | true =>
      cases hqa : q a with
      | true => exact absurd ⟨hpa, hqa⟩ (hdisj a)
      | false =>
        have hor : (p a || q a) = true := by simp [hpa]
        have hnq : ¬ (q a = true) := by rw [hqa]; simp
        rw [List.filter_cons, if_pos hor, List.filter_cons, if_pos hpa,
          List.filter_cons, if_neg hnq]
        simp only [List.length_cons]
        rw [ih]
        omega
    | false =>
      cases hqa : q a with
      | true =>
        have hor : (p a || q a) = true := by simp [hqa]
        have hnp : ¬ (p a = true) := by rw [hpa]; simp
        rw [List.filter_cons, if_pos hor, List.filter_cons, if_neg hnp,
          List.filter_cons, if_pos hqa]
        simp only [List.length_cons]
        rw [ih]
        omega
      | false =>
        have hor : ¬ ((p a || q a) = true) := by simp [hpa, hqa]
        have hnp : ¬ (p a = true) := by rw [hpa]; simp
        have hnq : ¬ (q a = true) := by rw [hqa]; simp
        rw [List.filter_cons, if_neg hor, List.filter_cons, if_neg hnp,
          List.filter_cons, if_neg hnq, ih]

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

/-- **The dense-order mirror (M4.4c δ-phase, the σ-side ζ-minimality core):**
    in any slice, an earlier position with a smaller-or-equal value has a
    smaller-or-equal dense rank (the tie term is position-monotone). -/
lemma normalize_dense_le_of_le {ps : PreSlice Q}
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length) (hij : i ≤ j)
    (hv : (ps[i]'hi).r ≤ (ps[j]'hj).r) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r ≤
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by
  -- the below-count grows with the threshold
  have hbelow : (ps.filter (fun e => e.r < (ps[i]'hi).r)).length ≤
      (ps.filter (fun e => e.r < (ps[j]'hj).r)).length := by
    refine filter_length_le_of_imp _ _ (fun e he => ?_) ps
    have h1 : e.r < (ps[i]'hi).r := by simpa using he
    simpa using Nat.lt_of_lt_of_le h1 hv
  -- the tie term is position-monotone (take i ⊆ take j)
  have htake : (ps.take i).Sublist (ps.take j) := by
    have h1 : ps.take i = (ps.take j).take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    rw [h1]
    exact List.take_sublist _ _
  by_cases heq : (ps[i]'hi).r = (ps[j]'hj).r
  · -- equal values: the tie term is position-monotone (take i ⊆ take j)
    have htake : ps.take i = (ps.take j).take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    have hsub : (ps.take i).Sublist (ps.take j) := by
      rw [htake]; exact List.take_sublist i (ps.take j)
    have htie : ((ps.take i).filter (fun e => e.r = (ps[i]'hi).r)).length ≤
        ((ps.take j).filter (fun e => e.r = (ps[i]'hi).r)).length :=
      List.Sublist.length_le (List.Sublist.filter _ hsub)
    have hD : ((ps.take j).filter (fun e => e.r = (ps[j]'hj).r)).length
        = ((ps.take j).filter (fun e => e.r = (ps[i]'hi).r)).length := by
      rw [heq]
    simp only [normalize, List.getElem_mapIdx]
    omega
  · -- strictly smaller: the below-vj class contains the below-vi class
    -- and all rank-=(vi) entries, in particular the tie entries of i
    have hvlt : (ps[i]'hi).r < (ps[j]'hj).r := Nat.lt_of_le_of_ne hv heq
    have hkey : (ps.filter (fun e => e.r < (ps[i]'hi).r)).length
        + (ps.filter (fun e => e.r = (ps[i]'hi).r)).length ≤
        (ps.filter (fun e => e.r < (ps[j]'hj).r)).length := by
      have hsplit : (ps.filter (fun e => decide (e.r < (ps[i]'hi).r)
            || decide (e.r = (ps[i]'hi).r))).length
          = (ps.filter (fun e => decide (e.r < (ps[i]'hi).r))).length
            + (ps.filter (fun e => decide (e.r = (ps[i]'hi).r))).length :=
        filter_or_length (fun e => decide (e.r < (ps[i]'hi).r))
          (fun e => decide (e.r = (ps[i]'hi).r))
          (fun e h => by
            simp at h
            omega) ps
      have himp : (ps.filter (fun e => decide (e.r < (ps[i]'hi).r)
            || decide (e.r = (ps[i]'hi).r))).length ≤
          (ps.filter (fun e => decide (e.r < (ps[j]'hj).r))).length :=
        filter_length_le_of_imp
          (fun e => decide (e.r < (ps[i]'hi).r) || decide (e.r = (ps[i]'hi).r))
          (fun e => decide (e.r < (ps[j]'hj).r))
          (fun e he => by
            simp only [Bool.or_eq_true, decide_eq_true_iff] at he ⊢
            omega) ps
      omega
    have hB : ((ps.take i).filter (fun e => e.r = (ps[i]'hi).r)).length ≤
        (ps.filter (fun e => e.r = (ps[i]'hi).r)).length :=
      List.Sublist.length_le (List.Sublist.filter _ (List.take_sublist i ps))
    simp only [normalize, List.getElem_mapIdx]
    omega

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

/-- The identity slot map (the Muller–Schupp pipeline): every position maps
    to itself. -/
def idSlotMap (ps : PreSlice Q) (k : ℕ) : SlotMap ps k where
  ω := fun a => a
  mono := fun _ _ h => h
  noskip := by
    intro b c hbc _ _; exact hbc
  noskip_at := by
    intro b c hbc _; exact hbc

/-- **The merge slot map IS a slot map (M4.4c δ-phase, the σ instantiation):**
    `grp` is monotone (`MergeSpec.mono`) and never skips a `< k` entry — the
    entry sits in its C1 singleton group, so any later position's group label
    is strictly larger.  The map is totalized by saturating at `grpMax` for
    out-of-range arguments (never consumed — the seam proofs only apply `ω`
    to in-range positions). -/
noncomputable def mergeSlotMapω {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (a : ℕ) : ℕ :=
  if h : a < ps.length then σ.grp ⟨a, h⟩ else σ.grpMax

noncomputable def mergeSlotMap {ps : PreSlice Q} {k K : ℕ} (σ : MergeSpec ps K)
    (hle : k ≤ K) : SlotMap ps k where
  ω := mergeSlotMapω σ
  mono := by
    intro a b hab
    unfold mergeSlotMapω
    by_cases hA : a < ps.length
    · by_cases hB : b < ps.length
      · have hAB : a < ps.length := Nat.lt_of_le_of_lt hab hB
        rw [dif_pos hA, dif_pos hB]
        exact σ.mono ⟨a, hA⟩ ⟨b, hB⟩ hab
      · rw [dif_pos hA, dif_neg hB]
        have hle := σ.grp_le_grpMax ⟨a, hA⟩
        omega
    · by_cases hB : b < ps.length
      · rw [dif_neg hA, dif_pos hB]
        omega
      · rw [dif_neg hA, dif_neg hB]
  noskip := by
    intro b c hbc hcl hlt
    unfold mergeSlotMapω
    have hB : (b : ℕ) < ps.length := b.isLt
    have hC : (c : ℕ) < ps.length := hcl
    rw [dif_pos hB, dif_pos hC]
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
    rw [dif_pos b.isLt, dif_pos c.isLt]
    have hmonoL : σ.grp ⟨(b : ℕ), b.isLt⟩ ≤ σ.grp ⟨(c : ℕ), c.isLt⟩ :=
      σ.mono ⟨(b : ℕ), b.isLt⟩ ⟨(c : ℕ), c.isLt⟩ (Nat.le_of_lt hbc)
    by_contra hge
    have heq : σ.grp ⟨(b : ℕ), b.isLt⟩ = σ.grp ⟨(c : ℕ), c.isLt⟩ :=
      Nat.le_antisymm hmonoL (Nat.not_lt.mp hge)
    have hEq : (↑b : ℕ) = (↑c : ℕ) :=
      σ.lt_k_single ⟨(c : ℕ), c.isLt⟩ (Nat.lt_of_lt_of_le hlt hle)
        ⟨(b : ℕ), b.isLt⟩ heq
    omega

/-- **The σ seam floor (M4.4c δ-phase S1):** if every value `v < k` occurs
    as a pruned rank (the quiet-values fact) and the merged entry at group
    `j'` has value `≥ k`, then the dense rank of the merged-normalized slice
    at `j'` is `≥ k` — the `< k` positions sit in singleton groups (C1), so
    their values survive the merge as `k` distinct merged values strictly
    below the slot's value; the tie term of the dense reranking only adds
    (`normalize_rank_ge_count`, duplicate-tolerant). -/
lemma merged_normalize_rank_ge_k {ps : PreSlice Q} {k K : ℕ} [Fintype Q]
    (σ : MergeSpec ps K) (hle : k ≤ K)
    (hquiet : ∀ v : ℕ, v < k → v ∈ ps.map (·.r))
    (j' : Fin (σ.grpMax + 1))
    (hval : k ≤ (mergedEntry ps σ j').r) :
    k ≤ ((normalize (mergeSlice ps σ))[(j' : ℕ)]'
      (by rw [normalize_length, mergeSlice_length]; exact j'.isLt)).r := by
  -- (1) every v < k occurs as a merged rank: its pruned position l has
  -- rank v < k, so l's group is a singleton (C1) whose merged value is v.
  have hquietM : ∀ v : ℕ, v < k → v ∈ (mergeSlice ps σ).map (·.r) := by
    intro v hv
    obtain ⟨e', he'_mem, he'_r⟩ := List.mem_map.mp (hquiet v hv)
    obtain ⟨l, hl_len, hl_eq⟩ := List.mem_iff_getElem.mp he'_mem
    have hlt : (ps[l]'hl_len).r < k := by rw [hl_eq]; omega
    have hget := mergeSlice_get_of_lt_k σ hle (⟨l, hl_len⟩ : Fin ps.length) hlt
    refine List.mem_map.mpr ⟨(mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩]'
      (mergeSlotOf σ ⟨l, hl_len⟩).isLt, List.getElem_mem _, ?_⟩
    · rw [hget]
      show (ps[l]'hl_len).r = v
      rw [hl_eq, he'_r]
  -- (2) the value at j' in the merged slice is the merged entry's value.
  have hz : (j' : ℕ) < (mergeSlice ps σ).length := by
    rw [mergeSlice_length]; exact j'.isLt
  have hval' : k ≤ ((mergeSlice ps σ)[(j' : ℕ)]'hz).r := by
    rw [mergeSlice_getElem σ j' hz]; exact hval
  -- (3) the pigeonhole at the merged slice + the ≥-count bound.
  have h_len := filter_below_length_ge_of_quiet (mergeSlice ps σ) k j'.val hz
    hquietM hval'
  have h_ge := normalize_rank_ge_count (mergeSlice ps σ) j'.val hz
  exact Nat.le_trans h_len h_ge

/-- **The group floor lifts (M4.4c δ-phase):** if the position `m` has rank
    `≥ k`, then the merged-normalized rank at its group is `≥ k` — every
    other member has rank `≥ k` (a `< k` member would be a C1 singleton,
    forcing it to be `m`), so M1 gives the merged value `≥ k` and S1 gives
    the dense rank.  This is the per-site glue for the σ survivor floor. -/
lemma merged_normalize_rank_ge_k_of_group_ge {ps : PreSlice Q} {k K : ℕ}
    [Fintype Q]
    (σ : MergeSpec ps K) (hle : k ≤ K)
    (hquiet : ∀ v : ℕ, v < k → v ∈ ps.map (·.r))
    (m : ℕ) (hm : m < ps.length)
    (hr_m : k ≤ (ps[m]'hm).r)
    (hG : σ.grp ⟨m, hm⟩ < σ.grpMax + 1) :
    k ≤ ((normalize (mergeSlice ps σ))[σ.grp ⟨m, hm⟩]'(by
      rw [normalize_length, mergeSlice_length]; exact hG)).r := by
  have hmem : ∀ i : Fin ps.length, σ.grp i = σ.grp ⟨m, hm⟩ →
      k ≤ (ps[i]'i.isLt).r := by
    intro i hi
    by_cases heq : (i : ℕ) = m
    · -- i = m: the assumed floor
      have hientry : (ps[i]'i.isLt).r = (ps[m]'hm).r := by
        have hFe : (⟨m, hm⟩ : Fin ps.length) = i := Fin.ext heq.symm
        subst hFe
        rfl
      rw [hientry]
      exact hr_m
    · -- i ≠ m: rank < k → singleton → i = m — contra
      by_contra hfin
      have hlt : (ps[i]'i.isLt).r < k := by omega
      have hsingle := σ.lt_k_single i (Nat.lt_of_lt_of_le hlt hle) ⟨m, hm⟩ hi.symm
      have heq' : (i : ℕ) = m := hsingle.symm
      omega
  have hM1 := mergedEntry_ge_of_members_ge σ ⟨σ.grp ⟨m, hm⟩, hG⟩ k hmem
  exact merged_normalize_rank_ge_k σ hle hquiet ⟨σ.grp ⟨m, hm⟩, hG⟩ hM1

lemma rc_survives_position {poolSize : ℕ}
    [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (j : Fin c.arity)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (hjk : (c.rank j : ℕ) < k) :
    ∃ (idx : ℕ), ∃ (hidx : idx < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).s = rightChild nba c j x ∧
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).r ≤ (c.rank j : ℕ) := by
  set ps := step nba c x
  have h_rc_mem : ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ ∈ ps :=
    rightChild_rank_is_original nba c j x
  have h_rc_ne : (rightChild nba c j x).Nonempty :=
    nonempty_of_rank_lt_domRank ps
      ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ h_rc_mem
      (by simp; exact hjk.trans_le hdom)
  obtain ⟨e_s, h_s_mem, h_s_s, h_s_le⟩ :=
    nonempty_entry_survives_prune_rank_le ps
      ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ h_rc_mem h_rc_ne
  obtain ⟨idx, h_idx_mem, h_idx_eq⟩ := List.mem_iff_getElem.mp h_s_mem
  have h_get_eq : (prune ps).slice.get ⟨idx, h_idx_mem⟩ = e_s := by
    rw [List.get_eq_getElem, h_idx_eq]
  refine ⟨idx, h_idx_mem, ?_, ?_⟩
  · rw [h_get_eq]; exact h_s_s
  · rw [h_get_eq]; exact h_s_le

/-- **Right-child survival position with EXACT rank under `domRank ≥ k`:**
    strengthens `rc_survives_position`: for a position `j` with rank `< k`, the
    surviving right-child entry in the pruned slice has EXACTLY the original
    rank `(c.rank j : ℕ)` — ranks below `domRank` are never consolidated
    (`prune_preserves_low_rank_nonempty`). This is the "no < k red/green"
    exactness of the thesis (det:1482–1490). -/
lemma rc_survives_position_exact {poolSize : ℕ}
    [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (j : Fin c.arity)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (hjk : (c.rank j : ℕ) < k) :
    ∃ (idx : ℕ), ∃ (hidx : idx < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).s = rightChild nba c j x ∧
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).r = (c.rank j : ℕ) := by
  set ps := step nba c x
  have h_rc_mem : ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ ∈ ps :=
    rightChild_rank_is_original nba c j x
  have h_rc_ne : (rightChild nba c j x).Nonempty :=
    nonempty_of_rank_lt_domRank ps
      ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ h_rc_mem
      (by simp; exact hjk.trans_le hdom)
  have hunique : ∀ e' ∈ ps, e'.s = rightChild nba c j x → e'.r = (c.rank j : ℕ) := by
    intro e' he' hs'
    have hpw := step_pairwise_disjoint nba c x
    obtain ⟨i', hi', hget⟩ := List.mem_iff_getElem.mp he'
    obtain ⟨irc, hirc, hgetrc⟩ := List.mem_iff_getElem.mp h_rc_mem
    have hget' : List.get (step nba c x) ⟨i', hi'⟩ = e' := by
      rw [List.get_eq_getElem]; exact hget
    have hgetrc' : List.get (step nba c x) ⟨irc, hirc⟩ =
        ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ := by
      rw [List.get_eq_getElem]; exact hgetrc
    have h_idx_eq : i' = irc := by
      by_contra hne_idx
      rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
      · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨irc, hirc⟩ hlt
        rw [hget', hgetrc'] at h_pair
        have h2 : Disjoint e'.s (rightChild nba c j x) := h_pair
        have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
        rw [hs', Set.inter_self] at h_inter
        exact absurd h_inter h_rc_ne.ne_empty
      · have h_pair := List.pairwise_iff_get.mp hpw ⟨irc, hirc⟩ ⟨i', hi'⟩ hgt
        rw [hgetrc', hget'] at h_pair
        have h2 : Disjoint (rightChild nba c j x) e'.s := h_pair
        have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
        rw [hs', Set.inter_self] at h_inter
        exact absurd h_inter h_rc_ne.ne_empty
    subst h_idx_eq
    have h := hget.symm.trans hgetrc
    rw [h]
  obtain ⟨e₂, he₂_mem, he₂_s, he₂_r⟩ :=
    prune_preserves_low_rank_nonempty ps ⟨rightChild nba c j x, (c.rank j : ℕ)⟩
      h_rc_mem h_rc_ne hunique (by simp; exact hjk.trans_le hdom)
  obtain ⟨idx, h_idx_mem, h_idx_eq⟩ := List.mem_iff_getElem.mp he₂_mem
  have h_get_eq : (prune ps).slice.get ⟨idx, h_idx_mem⟩ = e₂ := by
    rw [List.get_eq_getElem, h_idx_eq]
  refine ⟨idx, h_idx_mem, ?_, ?_⟩
  · rw [h_get_eq]; exact he₂_s
  · rw [h_get_eq]; exact he₂_r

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
              (fun h heq a ha => by injection heq with heq; subst heq; exact hps_acc e (by simp) a ha)
              (fun e' he' h heq => by injection heq with heq; subst heq; exact Disjoint.symm (hps_hd e' he'))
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
  show (prune ps).slice.Pairwise (fun a b => Disjoint a.s b.s)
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

/-! ## `prune` preserves the order of surviving entries (`.s` sequence) -/

/-- **Between-slot floor (generic):** if `ps[a]` and `ps[b]` are nonempty with
    `a < b`, every entry of `ps` strictly between `a` and `b` has rank `≥ B`,
    and `m` is a pruned-slice slot strictly between the survivor-slots of
    `ps[a]` and `ps[b]` (i.e. between `#(nonempty in ps.take a)` and
    `#(nonempty in ps.take b)`), then `pr[m].r ≥ B`.

    *Proof:* `pr[m]` carries the survivor of some `ps[j]` with `a < j < b`
    (position translation via the filtered-s-sequence equality and set
    injectivity). The survivor of `ps[j]` is the held entry emitted at the
    first nonempty index `jstar` after `j` (which exists and is `≤ b` since
    `ps[b]` is nonempty); its consolidated rank is `minD (ps[j].r :: T')`
    where `T'` collects the ranks of the empty entries in `(j, jstar)` — all
    inside `(a, b)`, hence `≥ B`; and `ps[j].r ≥ B` by `hB_win`. Both bounds
    feed `List.minD_ge`. -/
lemma prune_slice_rank_ge_between (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (B : ℕ) (a b : ℕ) (_ha : a < ps.length) (hb : b < ps.length) (_hab : a < b)
    (hne_b : (ps[b]'hb).s.Nonempty)
    (hB_win : ∀ (j : ℕ), a < j → j < b → ∀ hj : j < ps.length, B ≤ (ps[j]'hj).r)
    (i₀ : ℕ) (hi₀_lo : a < i₀) (hi₀_hi : i₀ < b)
    (hi₀ : i₀ < ps.length)
    (hne_i₀ : (ps[i₀]'hi₀).s.Nonempty)
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (hm_s : ((prune ps).slice[m]'hm).s = (ps[i₀]'hi₀).s) :
    B ≤ ((prune ps).slice[m]'hm).r := by
  have hB_i₀ : B ≤ (ps[i₀]'hi₀).r := hB_win i₀ hi₀_lo hi₀_hi hi₀
  -- the first nonempty index jstar after i₀ (exists since ps[b] is nonempty)
  obtain ⟨jstar, hjstar_lo, hjstar_hi, hjstar_ne, hjstar_min⟩ :=
    exists_first_nonempty_after ps (b - i₀) i₀ b
      (by omega) (by omega) hb hne_b
  obtain ⟨hjstar_len, hne_jstar⟩ := hjstar_ne
  -- list splits
  have hsplit1 : ps = ps.take i₀ ++ [ps[i₀]'hi₀] ++ ps.drop (i₀+1) := by
    have h1 : ps.take (i₀+1) = ps.take i₀ ++ [ps[i₀]'hi₀] := by
      rw [List.take_add_one]; simp [hi₀]
    have h2 : ps.take (i₀+1) ++ ps.drop (i₀+1) = ps := List.take_append_drop (i₀+1) ps
    conv_lhs => rw [← h2, h1]
  have hsplit2 : ps.drop (i₀+1) =
      (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1) := by
    have h4 : ps.drop jstar = [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1) := by
      have h1b : ps.take (jstar+1) ++ ps.drop (jstar+1) = ps := List.take_append_drop (jstar+1) ps
      rw [List.take_add_one] at h1b
      rw [show ps[jstar]? = some (ps[jstar]'hjstar_len) from by simp [hjstar_len],
        Option.toList_some] at h1b
      rw [List.append_assoc] at h1b
      have h3b : ps.take jstar ++ ps.drop jstar = ps := List.take_append_drop jstar ps
      have h4b : ps.take jstar ++ ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) =
          ps.take jstar ++ ps.drop jstar := h1b.trans h3b.symm
      exact List.append_right_injective _ h4b.symm
    calc ps.drop (i₀+1)
        = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ (ps.drop (i₀+1)).drop (jstar - (i₀+1)) :=
          (List.take_append_drop (jstar - (i₀+1)) (ps.drop (i₀+1))).symm
      _ = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ ps.drop jstar := by
            rw [List.drop_drop, show (i₀+1) + (jstar - (i₀+1)) = jstar from by omega]
      _ = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) := by
            rw [h4]
      _ = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1) :=
            (List.append_assoc _ _ _).symm
  -- walk chain: split at the snoc ps[i₀], walk the empties, emit at ps[jstar]
  obtain ⟨acc₁, hwalk1⟩ := pruneWalk_snoc_split (as := ps.take i₀) (e := ps[i₀]'hi₀)
    (b := ps.drop (i₀+1)) none [] ⟨[], [], []⟩ hne_i₀
  have hwalk1' : pruneWalk ps none [] ⟨[], [], []⟩ =
      pruneWalk (ps.drop (i₀+1)) (some (ps[i₀]'hi₀)) [] acc₁ := by
    conv_lhs => rw [hsplit1]
    exact hwalk1
  obtain ⟨T', acc₁', hwalk2, hT'bound, hT'pres⟩ :=
    pruneWalk_empties (em := (ps.drop (i₀+1)).take (jstar - (i₀+1)))
      (b := [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) (h := ps[i₀]'hi₀) [] acc₁
      (by
        intro g hg
        obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hg
        have hlen_drop : (ps.drop (i₀+1)).length = ps.length - (i₀+1) := List.length_drop
        have hlen_em : t < (ps.drop (i₀+1)).length := by
          have hsub : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).Sublist (ps.drop (i₀+1)) :=
            List.take_sublist _ _
          exact Nat.lt_of_lt_of_le ht hsub.length_le
        have hk : (i₀+1) + t < ps.length := by
          have hle : t ≤ (ps.drop (i₀+1)).length := Nat.le_of_lt hlen_em
          have h2 := hlen_drop
          omega
        have hlt_jstar : (i₀+1) + t < jstar := by
          have h1 : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).length
              = min (jstar - (i₀+1)) (ps.drop (i₀+1)).length := List.length_take
          have h2 := hlen_em
          have h3 := hjstar_lo
          omega
        have hg_ps : g = ps[(i₀+1) + t]'hk := by
          rw [← hget, List.getElem_take, List.getElem_drop]
        rw [hg_ps]
        exact hjstar_min ((i₀+1) + t) (by omega) hlt_jstar hk)
  have hwalk2' : pruneWalk (ps.drop (i₀+1)) (some (ps[i₀]'hi₀)) [] acc₁ =
      pruneWalk ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) (some (ps[i₀]'hi₀)) T' acc₁' := by
    conv_lhs => rw [hsplit2, List.append_assoc]
    exact hwalk2
  rw [List.cons_append] at hwalk2
  have hstep3 : pruneWalk ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) (some (ps[i₀]'hi₀)) T' acc₁' =
      pruneWalk (ps.drop (jstar+1)) (some (ps[jstar]'hjstar_len)) []
        {acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat} :=
    pruneWalk_cons_held_eq (f := ps[jstar]'hjstar_len) (rest := ps.drop (jstar+1))
      (h := ps[i₀]'hi₀) T' acc₁' hne_jstar
  -- the emitted entry's rank ≥ B
  have hT'_le : ∀ y ∈ T', B ≤ y := by
    intro y hy
    rcases hT'bound y hy with hmem | horg
    · exact absurd hmem (by simp)
    · obtain ⟨g, hg_mem, hg_r⟩ := horg
      obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hg_mem
      have hlen_drop : (ps.drop (i₀+1)).length = ps.length - (i₀+1) := List.length_drop
      have hk : (i₀+1) + t < ps.length := by
        have hsub : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).Sublist (ps.drop (i₀+1)) :=
          List.take_sublist _ _
        have hlt : t < (ps.drop (i₀+1)).length := Nat.lt_of_lt_of_le ht hsub.length_le
        have h2 := hlen_drop
        omega
      have hlt_jstar : (i₀+1) + t < jstar := by
        have hsub : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).Sublist (ps.drop (i₀+1)) :=
          List.take_sublist _ _
        have h1 : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).length
            = min (jstar - (i₀+1)) (ps.drop (i₀+1)).length := List.length_take
        have h2 := ht
        have h3 := hjstar_lo
        omega
      have hg_ps : g = ps[(i₀+1) + t]'hk := by
        rw [← hget, List.getElem_take, List.getElem_drop]
      rw [← hg_r, hg_ps]
      exact hB_win ((i₀+1) + t) (by omega) (by omega) (by omega)
  have hminD : B ≤ List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T') := by
    refine List.minD_ge ((ps[i₀]'hi₀).r :: T') (ps[i₀]'hi₀).r hB_i₀ ?_
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hyT
    · exact hB_i₀
    · exact hT'_le y hyT
  -- the emitted entry lives in the final pruned slice, at slot m
  have hout : pruneWalk ps none [] ⟨[], [], []⟩ =
      pruneWalk (ps.drop (jstar+1)) (some (ps[jstar]'hjstar_len)) []
        {acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat} :=
    hwalk1'.trans (hwalk2'.trans hstep3)
  set acc'' := {acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat} with hacc''
  let hE : PreEntry Q := PreEntry.mk (ps[i₀]'hi₀).s
      (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T'))
  have hE_mem_acc : hE ∈ ({acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat} : PruneWalkResult Q).sliceRev := by
    show hE ∈ PreEntry.mk (ps[i₀]'hi₀).s
        (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev
    exact List.mem_cons_self
  have hE_mem_final : hE ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev := by
    rw [hout]
    exact pruneWalk_preserve (ps.drop (jstar+1)) (some (ps[jstar]'hjstar_len)) [] acc'' hE
      hE_mem_acc
  -- pr.slice = sliceRev.reverse; e* ∈ pr.slice at some index idx = m
  have hpr_slice : (prune ps).slice =
      (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse := rfl
  obtain ⟨idx, hidx, hidx_get⟩ :=
    List.mem_iff_getElem.mp
      (List.mem_reverse.mpr hE_mem_final)
  have hidx_s : ((prune ps).slice[idx]'hidx).s = (ps[i₀]'hi₀).s := by
    have h1 : ((prune ps).slice[idx]'hidx : PreEntry Q) = hE := hidx_get
    rw [h1]
  have hidx_eq : idx = m :=
    prune_slice_set_injective ps hdisj_ps idx m hidx hm (hidx_s.trans hm_s.symm)
  subst hidx_eq
  calc B ≤ List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T') := hminD
    _ = ((prune ps).slice[idx]'hidx).r := by
        rw [show ((prune ps).slice[idx]'hidx : PreEntry Q) = hE from hidx_get]

/-- The `.s` sequence produced by `pruneWalk` equals the accumulator's `.s`
    sequence, then the held entry's `.s`, then the remaining list's `.s`
    sequence filtered to non-emptiness. This is the order-preservation engine:
    surviving entries appear in their original relative order. -/
lemma pruneWalk_s_rev_reverse_eq_append (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) :
    ((pruneWalk l held tr ac).sliceRev.reverse.map (·.s))
      = ac.sliceRev.reverse.map (·.s)
        ++ (held.toList.map (·.s))
        ++ (l.filter (·.s.Nonempty)).map (·.s) := by
  induction l generalizing held tr ac with
  | nil =>
    simp only [pruneWalk]
    cases held with
    | none => simp
    | some h =>
      show (⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev).reverse.map (·.s) = _
      rw [List.reverse_cons, List.map_append]
      simp [Option.toList_some]
  | cons e rest ih =>
    by_cases he : e.s.Nonempty
    · have hhe : decide e.s.Nonempty = true := decide_eq_true_iff.mpr he
      have hfilter : (e :: rest).filter (·.s.Nonempty) = e :: rest.filter (·.s.Nonempty) := by
        simp only [List.filter_cons, hhe, if_true]
      cases held with
      | none =>
        have h1 := ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat }
        have hw : pruneWalk (e :: rest) none tr ac
            = pruneWalk rest (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat } := by
          simp only [pruneWalk]
          rw [if_pos he]
        rw [hw, h1, hfilter]
        simp [Option.toList_none]
      | some h =>
        have h1 := ih (some e) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat }
        have hw : pruneWalk (e :: rest) (some h) tr ac
            = pruneWalk rest (some e) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat } := by
          simp only [pruneWalk]
          rw [if_pos he]
        rw [hw, h1, hfilter, List.reverse_cons, List.map_append]
        simp [Option.toList_some, List.append_assoc]
    · have hhe : decide e.s.Nonempty = false := decide_eq_false_iff_not.mpr he
      have hfilter : (e :: rest).filter (·.s.Nonempty) = rest.filter (·.s.Nonempty) := by
        simp only [List.filter_cons, hhe, if_neg (show ¬ (false = true) from Bool.false_ne_true)]
      have hw : pruneWalk (e :: rest) held tr ac
          = pruneWalk rest held (e.r :: tr)
            { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat } := by
        simp only [pruneWalk]
        rw [if_neg he]
      rw [hw, ih held (e.r :: tr) _, hfilter]

/-- **The pruned slice's `.s` sequence is the filtered input's `.s` sequence:**
    every non-empty entry survives, in order. -/
lemma prune_slice_map_s_eq_filter_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune ps).slice.map (·.s) = (ps.filter (·.s.Nonempty)).map (·.s) := by
  show ((pruneWalk ps none [] ⟨[], [], []⟩).sliceRev).reverse.map (·.s) = _
  rw [pruneWalk_s_rev_reverse_eq_append ps none [] ⟨[], [], []⟩]
  simp [Option.toList_none]

/-- Position of a non-empty element inside the filtered list (getElem? form to
    avoid dependent index rewrites): element `l[i]` (non-empty) sits at position
    `#(non-empty among l[0..i))`. -/
lemma filter_getElem?_of_nonempty (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i : ℕ) (hi : i < l.length) (hne : (l[i]'hi).s.Nonempty) :
    (l.filter (·.s.Nonempty))[((l.take i).filter (·.s.Nonempty)).length]? = some (l[i]'hi) := by
  have hne' : decide (l[i]'hi).s.Nonempty = true := decide_eq_true_iff.mpr hne
  have h_decomp : l = l.take i ++ [l[i]'hi] ++ l.drop (i + 1) := by
    have h2 : l[i]'hi :: l.drop (i + 1) = l.drop i := List.getElem_cons_drop hi
    have h3 : [l[i]'hi] ++ l.drop (i + 1) = l[i]'hi :: l.drop (i + 1) := rfl
    have h4 : l.take i ++ [l[i]'hi] ++ l.drop (i + 1) = l := by
      rw [List.append_assoc, h3, h2, List.take_append_drop]
    rw [h4]
  have h_sing : [l[i]'hi].filter (·.s.Nonempty) = [l[i]'hi] := by
    simp only [List.filter_cons, List.filter_nil, if_pos hne']
  have h_filter : l.filter (·.s.Nonempty)
      = (l.take i).filter (·.s.Nonempty) ++ [l[i]'hi] ++ (l.drop (i + 1)).filter (·.s.Nonempty) := by
    conv_lhs => rw [h_decomp]
    rw [List.filter_append, List.filter_append, h_sing]
  rw [h_filter, List.append_assoc, List.getElem?_append]
  have hlt : ¬ ((l.take i).filter (·.s.Nonempty)).length <
      ((l.take i).filter (·.s.Nonempty)).length := lt_irrefl _
  rw [if_neg hlt]
  have hsub : ((l.take i).filter (·.s.Nonempty)).length -
      ((l.take i).filter (·.s.Nonempty)).length = 0 := Nat.sub_self _
  rw [hsub]
  simp

/-- The filtered-position is strictly monotone: if `i < j` are both non-empty,
    the position of `l[i]` in `l.filter (·.s.Nonempty)` is strictly less than
    the position of `l[j]`. -/
lemma filter_nonempty_position_lt (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hi : i < l.length) (_hj : j < l.length) (hij : i < j)
    (hne_i : (l[i]'hi).s.Nonempty) :
    ((l.take i).filter (·.s.Nonempty)).length < ((l.take j).filter (·.s.Nonempty)).length := by
  -- take (i+1) = take i ++ [l[i]], so filter length grows by 1; take (i+1) <+ take j.
  have h_take : l.take (i + 1) = l.take i ++ [l[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have h_sing : [l[i]'hi].filter (·.s.Nonempty) = [l[i]'hi] := by
    have hne' : decide (l[i]'hi).s.Nonempty = true := decide_eq_true_iff.mpr hne_i
    simp only [List.filter_cons, List.filter_nil, if_pos hne']
  have h1 : ((l.take (i + 1)).filter (·.s.Nonempty)).length
      = ((l.take i).filter (·.s.Nonempty)).length + 1 := by
    rw [h_take, List.filter_append, h_sing, List.length_append]
    simp
  have h2 : List.Sublist ((l.take (i + 1)).filter (·.s.Nonempty)) ((l.take j).filter (·.s.Nonempty)) := by
    have hsub : List.Sublist (l.take (i + 1)) (l.take j) := by
      have htk : l.take (i + 1) = (l.take j).take (i + 1) := by
        rw [List.take_take]
        congr 1
        omega
      rw [htk]
      exact List.take_sublist (i + 1) (l.take j)
    exact hsub.filter _
  have h3 := h2.length_le
  omega

/-- The surviving entry in the pruned slice corresponding to a non-empty input
    element `ps[i]`: it sits at position `#(non-empty among ps[0..i))`. -/
lemma prune_slice_getElem_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i : ℕ) (hi : i < ps.length) (hne : (ps[i]'hi).s.Nonempty) :
    ∃ (a : ℕ) (ha : a < (prune ps).slice.length),
      ((prune ps).slice[a]'ha).s = (ps[i]'hi).s ∧
      a = ((ps.take i).filter (·.s.Nonempty)).length := by
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have hgm := filter_getElem?_of_nonempty ps i hi hne
  -- (slice.map s)[a]? = some (ps[i].s) where a = filter-position
  have h_a? : ((prune ps).slice.map (·.s))[((ps.take i).filter (·.s.Nonempty)).length]?
      = some (ps[i]'hi).s := by
    rw [hmap, List.getElem?_map, hgm]
    rfl
  -- numeric bound
  have h_lt : ((ps.take i).filter (·.s.Nonempty)).length < (prune ps).slice.length := by
    by_contra hcon
    push Not at hcon
    have hlm : ((prune ps).slice.map (·.s)).length = (prune ps).slice.length := by simp
    have hnone : ((prune ps).slice.map (·.s))[((ps.take i).filter (·.s.Nonempty)).length]?
        = none := by
      rw [List.getElem?_eq_none_iff]
      omega
    rw [hnone] at h_a?
    simp at h_a?
  refine ⟨_, h_lt, ?_, rfl⟩
  -- value identification
  have h1 := h_a?
  have h_len_map : ((ps.take i).filter (·.s.Nonempty)).length
      < ((prune ps).slice.map (·.s)).length := by
    have hlm : ((prune ps).slice.map (·.s)).length = (prune ps).slice.length := by simp
    omega
  rw [List.getElem?_eq_getElem h_len_map] at h1
  have hinj := Option.some.inj h1
  simpa using hinj

/-- A pruned-slice slot carrying the set of a nonempty entry `ps[j]` is exactly
    the survivor-slot `#(nonempty in ps.take j)`. -/
lemma prune_slice_slot_eq_filter_count (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (j : ℕ) (hj : j < ps.length) (hne : (ps[j]'hj).s.Nonempty)
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (hm_s : ((prune ps).slice[m]'hm).s = (ps[j]'hj).s) :
    m = ((ps.take j).filter (·.s.Nonempty)).length := by
  obtain ⟨a, ha, ha_s, rfl_a⟩ := prune_slice_getElem_of_nonempty ps j hj hne
  have hsame : ((prune ps).slice[m]'hm).s = ((prune ps).slice[a]'ha).s := by
    rw [hm_s, ha_s]
  have : m = a := prune_slice_set_injective ps hdisj_ps m a hm ha hsame
  rw [this]; exact rfl_a

/-- A nonempty pruned-slice slot's set comes from some nonempty entry of `ps`. -/
lemma prune_slice_mem_s_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (_hne : ((prune ps).slice[m]'hm).s.Nonempty) :
    ∃ (j : ℕ) (hj : j < ps.length),
      (ps[j]'hj).s = ((prune ps).slice[m]'hm).s ∧ (ps[j]'hj).s.Nonempty := by
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have hmem : ((prune ps).slice[m]'hm).s ∈
      ((prune ps).slice.map (·.s)) :=
    List.mem_map.mpr ⟨(prune ps).slice[m]'hm, List.mem_iff_getElem.mpr ⟨m, hm, rfl⟩, rfl⟩
  rw [hmap] at hmem
  obtain ⟨e, he_mem, he_s⟩ := List.mem_map.mp hmem
  have he_filt := (List.mem_filter.mp he_mem).2
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he_mem).1
  refine ⟨j, hj, ?_, ?_⟩
  · rw [hje]; exact he_s
  · rw [hje]; exact decide_eq_true_iff.mp he_filt

/-- **Between-slot floor (packaged):** if `ps[a]` and `ps[b]` are nonempty with
    `a < b`, every entry of `ps` strictly between them has rank `≥ B`, and `m`
    is a pruned-slice slot strictly between the survivor-slots of `ps[a]` and
    `ps[b]`, then `pr[m].r ≥ B`. -/
lemma prune_slice_rank_ge_between_slots (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (B : ℕ) (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length) (hab : a < b)
    (hne_b : (ps[b]'hb).s.Nonempty)
    (hB_win : ∀ (j : ℕ), a < j → j < b → ∀ hj : j < ps.length, B ≤ (ps[j]'hj).r)
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (hgt : ((ps.take a).filter (·.s.Nonempty)).length < m)
    (hlt : m < ((ps.take b).filter (·.s.Nonempty)).length) :
    B ≤ ((prune ps).slice[m]'hm).r := by
  have hne_m : ((prune ps).slice[m]'hm).s.Nonempty :=
    prune_keeps_nonempty ps ((prune ps).slice[m]'hm) (List.getElem_mem hm)
  obtain ⟨j, hj, hjs, hjne⟩ := prune_slice_mem_s_of_nonempty ps m hm hne_m
  have hm_count : m = ((ps.take j).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj_ps j hj hjne m hm hjs.symm
  have hj_gt : a < j := by
    by_contra hcon
    push Not at hcon
    have hmono := filter_nonempty_position_mono ps j a (Nat.le_of_lt_succ (by omega))
    omega
  have hj_lt : j < b := by
    by_contra hcon
    push Not at hcon
    have hmono := filter_nonempty_position_mono ps b j hcon
    omega
  exact prune_slice_rank_ge_between ps hdisj_ps B a b ha hb hab hne_b hB_win j
    hj_gt hj_lt hj hjne m hm (by rw [hjs])

/-! ### M4.4c G-phase helpers (extracted once; consumed by both step proofs) -/

/-- **The last nonempty entry before a target (the absorber idiom, deduped):**
    with a nonempty entry at `base`, there is a LAST nonempty entry at some
    `iM ∈ [base, target)`, and everything strictly between `iM` and `target`
    is empty.  The four absorber sites of the ≥k seam (the two `Nat.find`
    dances at the boundary cruxes, and the head comparisons) instantiate
    this. -/
lemma last_nonempty_before (ps : PreSlice Q)
    (base target : ℕ) (hbase : base < target) (htgt : target < ps.length)
    (hb : base < ps.length) (hbs : (ps[base]'hb).s.Nonempty) :
    ∃ (iM : ℕ) (hiM : iM < ps.length),
      base ≤ iM ∧ iM < target ∧ (ps[iM]'hiM).s.Nonempty ∧
      ∀ (i' : ℕ), iM < i' → i' < target → ∀ (x : PreEntry Q),
      ps[i']? = some x → ¬ x.s.Nonempty := by
  classical
  have hP_vac : ∀ i' : ℕ, target ≤ i' → i' < target →
      ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty :=
    fun i' hn hi' x hx => absurd hi' (by omega)
  have hex_p : ∃ n : ℕ, ∀ i' : ℕ, n ≤ i' → i' < target →
      ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty :=
    ⟨target, hP_vac⟩
  have hfind_spec : ∀ i' : ℕ, Nat.find hex_p ≤ i' → i' < target →
      ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty :=
    Nat.find_spec hex_p
  have hfind_le : Nat.find hex_p ≤ target := Nat.find_min' hex_p hP_vac
  have hfind_gt : base < Nat.find hex_p := by
    by_contra hle
    have hle' : Nat.find hex_p ≤ base := by omega
    have hspec := hfind_spec base hle' hbase
    exact hspec _ (List.getElem?_eq_getElem hb) hbs
  let iM := Nat.find hex_p - 1
  have hiM_N : iM < target := by omega
  have hiM_ge : base ≤ iM := by omega
  have hiM_len : iM < ps.length := by omega
  have hiM_some : ∃ x : PreEntry Q, ps[iM]? = some x ∧ x.s.Nonempty := by
    by_contra hempty2
    push Not at hempty2
    have hpm : ∀ i' : ℕ, iM ≤ i' → i' < target →
        ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty := by
      intro i' hi1 hi2 x hx
      rcases Nat.lt_or_ge i' (Nat.find hex_p) with hlt | hge
      · have hii : i' = iM := by omega
        subst hii
        intro hne
        exact hne.ne_empty (hempty2 x hx)
      · exact hfind_spec i' hge hi2 x hx
    have hle' : iM < Nat.find hex_p := by omega
    have hnot := Nat.find_min hex_p hle' hpm
    omega
  obtain ⟨x, hx_some, hxs⟩ := hiM_some
  have hx_get : ps[iM]'hiM_len = x := by
    have h1 : ps[iM]? = some (ps[iM]'hiM_len) := List.getElem?_eq_getElem hiM_len
    rw [h1] at hx_some
    exact Option.some.inj hx_some
  have hxs_get : (ps[iM]'hiM_len).s.Nonempty := by rw [hx_get]; exact hxs
  refine ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, ?_⟩
  intro i' hi1 hi2 x hx
  exact hfind_spec i' (by omega) hi2 x hx

/-- **The pruned-survivor position of a nonempty step entry (the LC/RC-case
    opening idiom, deduped):** a nonempty step entry survives the prune at
    some pruned position with the same set and a rank `≤` the original. -/
lemma pruned_survivor_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (E : PreEntry Q) (hE : E ∈ ps) (hE_ne : E.s.Nonempty) :
    ∃ (u : ℕ) (hu : u < (prune ps).slice.length),
      ((prune ps).slice[u]'hu).s = E.s ∧ ((prune ps).slice[u]'hu).r ≤ E.r := by
  obtain ⟨e, hemem, hes, her⟩ := nonempty_entry_survives_prune_rank_le ps E hE hE_ne
  obtain ⟨u, hu, hu_eq⟩ := List.mem_iff_getElem.mp hemem
  exact ⟨u, hu, by rw [hu_eq]; exact hes, by rw [hu_eq]; exact her⟩

/-- **The consolidated-into-green floor (deduped):** if the step's `e₀`-set
    entry has a unique original rank and its pruned image `e₁` has a DIFFERENT
    rank, then `e₁` was consolidated, its rank is green, hence
    `≥ (prune ps).domRank` — no room hypothesis. -/
lemma consolidated_green_floor (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e₀ : PreEntry Q) (he₀ : e₀ ∈ ps) (hne₀ : e₀.s.Nonempty)
    (huni : ∀ e' ∈ ps, e'.s = e₀.s → e'.r = e₀.r)
    (e₁ : PreEntry Q) (he₁ : e₁ ∈ (prune ps).slice) (hs₁ : e₁.s = e₀.s)
    (hdiff : e₁.r ≠ e₀.r) :
    (prune ps).domRank ≤ e₁.r := by
  have h_in_empty : e₁.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
    consolidated_lt_original_in_ranksAtEmpty ps e₀ he₀ hne₀ huni e₁.r
      ⟨e₁, he₁, hs₁, rfl⟩ hdiff
  have h_r_in_slice : e₁.r ∈ (prune ps).slice.map (·.r) :=
    List.mem_map.mpr ⟨e₁, he₁, rfl⟩
  have h_green : e₁.r ∈ (prune ps).green :=
    (green_iff_in_slice_and_ranksAtEmpty ps e₁.r).mpr ⟨h_r_in_slice, h_in_empty⟩
  exact domRank_le_of_green ps e₁.r h_green

/-- **LC(p)/RC(p) survivor positions are adjacent (M4.4c G2):** with both
    children nonempty, their entries' pruned positions differ by one — L(p)
    sits at step-index `2p`, R(p) at `2p+1`, and L(p)'s nonemptiness steps
    the filter count. -/
lemma lc_rc_survivor_positions_adjacent {poolSize : ℕ}
    [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (p : Fin c.arity)
    (h_lc_ne : (leftChild nba c p x).Nonempty) (h_rc_ne : (rightChild nba c p x).Nonempty)
    (u_lc u_rc : ℕ)
    (hu_lc_mem : u_lc < (prune (step nba c x)).slice.length)
    (hu_rc_mem : u_rc < (prune (step nba c x)).slice.length)
    (hu_lc_s : ((prune (step nba c x)).slice[u_lc]'hu_lc_mem).s = leftChild nba c p x)
    (hu_rc_s : ((prune (step nba c x)).slice[u_rc]'hu_rc_mem).s = rightChild nba c p x) :
    u_rc = u_lc + 1 := by
  let ps := step nba c x
  have hdisj := step_pairwise_disjoint nba c x
  have hinj := prune_slice_set_injective ps hdisj
  have hp2 : 2*(p:ℕ) < ps.length := by rw [step_length nba c x]; omega
  have hp21 : 2*(p:ℕ)+1 < ps.length := by rw [step_length nba c x]; omega
  have h_ps_2p : (ps[2*(p:ℕ)]'hp2) = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ := by
    obtain ⟨_hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_leftChild nba c x p)
    exact hget
  have h_ps_2p1 : (ps[2*(p:ℕ)+1]'hp21) = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ := by
    obtain ⟨_hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x p)
    exact hget
  have h_lc_ps : (ps[2*(p:ℕ)]'hp2).s.Nonempty := by rw [h_ps_2p]; exact h_lc_ne
  have h_rc_ps : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by rw [h_ps_2p1]; exact h_rc_ne
  obtain ⟨a_lc, ha_lc, ha_lc_s, ha_lc_eq⟩ := prune_slice_getElem_of_nonempty ps _ hp2 h_lc_ps
  obtain ⟨a_rc, ha_rc, ha_rc_s, ha_rc_eq⟩ := prune_slice_getElem_of_nonempty ps _ hp21 h_rc_ps
  have ha_lc_s' : ((prune ps).slice[a_lc]'ha_lc).s = leftChild nba c p x := by
    rw [ha_lc_s, h_ps_2p]
  have ha_rc_s' : ((prune ps).slice[a_rc]'ha_rc).s = rightChild nba c p x := by
    rw [ha_rc_s, h_ps_2p1]
  have h_alc : a_lc = u_lc := hinj a_lc u_lc ha_lc hu_lc_mem (ha_lc_s'.trans hu_lc_s.symm)
  have h_arc : a_rc = u_rc := hinj a_rc u_rc ha_rc hu_rc_mem (ha_rc_s'.trans hu_rc_s.symm)
  have h_take : ps.take (2*(p:ℕ)+1) = ps.take (2*(p:ℕ)) ++ [ps[2*(p:ℕ)]'hp2] := by
    rw [List.take_add_one,
      show (ps[2*(p:ℕ)]? = some (ps[2*(p:ℕ)]'hp2)) from List.getElem?_eq_getElem _]
    simp
  have h_count : ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length =
      ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length + 1 := by
    have h1 : (ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty) =
        ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)) ++
          ([ps[2*(p:ℕ)]'hp2].filter (·.s.Nonempty)) := by
      rw [h_take, List.filter_append]
    rw [h1, List.length_append]
    have h2 : ([ps[2*(p:ℕ)]'hp2].filter (·.s.Nonempty)).length = 1 := by
      have h_dec : decide ((ps[2*(p:ℕ)]'hp2).s.Nonempty) = true :=
        decide_eq_true_iff.mpr h_lc_ps
      simp [h_dec]
    rw [h2]
  rw [← h_arc, ← h_alc, ha_rc_eq, ha_lc_eq, h_count]

/-- **Position uniqueness by set (M4.4c G8'):** in a set-pairwise-disjoint
    slice with nonempty entries, two positions carrying the same set coincide
    (their entries would otherwise be disjoint yet equal and nonempty).  The
    position-level form the σ C-cases consume on the merged-normalized
    slice. -/
lemma slice_set_injective (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (hne : ∀ (i : ℕ) (hi : i < ps.length), (ps[i]'hi).s.Nonempty)
    (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length)
    (h : (ps[a]'ha).s = (ps[b]'hb).s) : a = b := by
  by_contra hne_ab
  rcases Nat.lt_or_gt_of_ne hne_ab with hlt | hgt
  · have h_pair := List.pairwise_iff_get.mp hpw ⟨a, ha⟩ ⟨b, hb⟩ hlt
    simp only [List.get_eq_getElem] at h_pair
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [h, Set.inter_self] at h_inter
    exact absurd h_inter (hne b hb).ne_empty
  · have h_pair := List.pairwise_iff_get.mp hpw ⟨b, hb⟩ ⟨a, ha⟩ hgt
    simp only [List.get_eq_getElem] at h_pair
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [← h, Set.inter_self] at h_inter
    exact absurd h_inter (hne a ha).ne_empty

/-- **Entry uniqueness by set (M4.4c G8):** in a set-pairwise-disjoint slice,
    two nonempty-set entries with the same set are the same entry (else their
    sets would be disjoint yet equal and nonempty).  The `step_profile_mono`
    sites used three inline copies of this dance. -/
lemma pairwise_set_entry_eq
    (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (e₁ e₂ : PreEntry Q) (he₁ : e₁ ∈ ps) (he₂ : e₂ ∈ ps)
    (hne : e₁.s.Nonempty) (hset : e₁.s = e₂.s) : e₁ = e₂ := by
  obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp he₁
  obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp he₂
  have hget₁' : List.get ps ⟨i₁, hi₁⟩ = e₁ := by rw [List.get_eq_getElem]; exact hget₁
  have hget₂' : List.get ps ⟨i₂, hi₂⟩ = e₂ := by rw [List.get_eq_getElem]; exact hget₂
  have h_idx_eq : i₁ = i₂ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hlt
      rw [hget₁', hget₂'] at h_pair
      have h2 : Disjoint e₁.s e₂.s := h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
      rw [← hset, Set.inter_self] at h_inter
      exact absurd h_inter hne.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₂, hi₂⟩ ⟨i₁, hi₁⟩ hgt
      rw [hget₂', hget₁'] at h_pair
      have h2 : Disjoint e₂.s e₁.s := h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
      rw [← hset, Set.inter_self] at h_inter
      exact absurd h_inter hne.ne_empty
  subst h_idx_eq
  exact hget₁'.symm.trans hget₂'

/-- The Fin/get form of `prune_slice_set_injective` (the pairwise-disjoint
    pruned slice's sets are unique per position — the ψ-iqueness idiom). -/
lemma prune_slice_get_set_injective (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hps : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (a b : Fin (prune ps).slice.length)
    (h : ((prune ps).slice.get a).s = ((prune ps).slice.get b).s) : a = b := by
  have h1 : ((prune ps).slice.get a).s = ((prune ps).slice[a.val]'a.isLt).s := rfl
  have h2 : ((prune ps).slice.get b).s = ((prune ps).slice[b.val]'b.isLt).s := rfl
  exact Fin.ext (prune_slice_set_injective ps hps a.val b.val a.isLt b.isLt
    (by rw [← h1, ← h2]; exact h))

/-- **Order preservation (`W11`):** the surviving entries' relative order in the
    pruned slice matches their order in the input. -/
lemma prune_slice_s_order (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length) (hij : i < j)
    (hne_i : (ps[i]'hi).s.Nonempty) (hne_j : (ps[j]'hj).s.Nonempty) :
    ∃ (a b : ℕ) (ha : a < (prune ps).slice.length) (hb : b < (prune ps).slice.length),
      ((prune ps).slice[a]'ha).s = (ps[i]'hi).s ∧
      ((prune ps).slice[b]'hb).s = (ps[j]'hj).s ∧
      a < b := by
  obtain ⟨a, ha, ha_s, rfl_a⟩ := prune_slice_getElem_of_nonempty ps i hi hne_i
  obtain ⟨b, hb, hb_s, rfl_b⟩ := prune_slice_getElem_of_nonempty ps j hj hne_j
  have hlt : a < b := by
    rw [rfl_a, rfl_b]
    exact filter_nonempty_position_lt ps i j hi hj hij hne_i
  exact ⟨a, b, ha, hb, ha_s, hb_s, hlt⟩


/-- **Right-child slice positions are order-preserving:** for two `< k`-rank
    positions `j₁ < j₂`, their surviving right-child entries appear in the
    pruned slice in the same order. Uses `prune_slice_s_order` on the step
    indices `2*j₁+1 < 2*j₂+1` and set-position uniqueness
    (`prune_slice_set_injective`). -/
lemma rc_pos_monotone {poolSize : ℕ}
    [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (j₁ j₂ : Fin c.arity) (hj₁ : (c.rank j₁ : ℕ) < k) (hj₂ : (c.rank j₂ : ℕ) < k)
    (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (i₁ : ℕ) (hi₁ : i₁ < (prune (step nba c x)).slice.length)
    (hg₁ : ((prune (step nba c x)).slice.get ⟨i₁, hi₁⟩).s = rightChild nba c j₁ x)
    (i₂ : ℕ) (hi₂ : i₂ < (prune (step nba c x)).slice.length)
    (hg₂ : ((prune (step nba c x)).slice.get ⟨i₂, hi₂⟩).s = rightChild nba c j₂ x) :
    i₁ < i₂ := by
  have hne₁ : (rightChild nba c j₁ x).Nonempty :=
    nonempty_of_rank_lt_domRank (step nba c x) ⟨rightChild nba c j₁ x, (c.rank j₁ : ℕ)⟩
      (rightChild_rank_is_original nba c j₁ x) (by simp; exact hj₁.trans_le hdom)
  have hne₂ : (rightChild nba c j₂ x).Nonempty :=
    nonempty_of_rank_lt_domRank (step nba c x) ⟨rightChild nba c j₂ x, (c.rank j₂ : ℕ)⟩
      (rightChild_rank_is_original nba c j₂ x) (by simp; exact hj₂.trans_le hdom)
  have hpos₁ : 2*(j₁:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hpos₂ : 2*(j₂:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hs₁ : ((step nba c x)[2*(j₁:ℕ)+1]'hpos₁).s = rightChild nba c j₁ x := by
    obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x j₁)
    have hval : (step nba c x)[2*(j₁:ℕ)+1]'hpos₁ =
        ⟨rightChild nba c j₁ x, (c.rank j₁ : ℕ)⟩ := hget
    rw [hval]
  have hs₂ : ((step nba c x)[2*(j₂:ℕ)+1]'hpos₂).s = rightChild nba c j₂ x := by
    obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x j₂)
    have hval : (step nba c x)[2*(j₂:ℕ)+1]'hpos₂ =
        ⟨rightChild nba c j₂ x, (c.rank j₂ : ℕ)⟩ := hget
    rw [hval]
  obtain ⟨a, b, ha, hb, ha_s, hb_s, hab⟩ :=
    prune_slice_s_order (step nba c x) (2*(j₁:ℕ)+1) (2*(j₂:ℕ)+1) hpos₁ hpos₂ (by omega)
      (by rw [hs₁]; exact hne₁) (by rw [hs₂]; exact hne₂)
  have hra : ((prune (step nba c x)).slice[a]'ha).s = rightChild nba c j₁ x :=
    ha_s.trans hs₁
  have hrb : ((prune (step nba c x)).slice[b]'hb).s = rightChild nba c j₂ x :=
    hb_s.trans hs₂
  have hg₁' : ((prune (step nba c x)).slice[i₁]'hi₁).s = rightChild nba c j₁ x := hg₁
  have hg₂' : ((prune (step nba c x)).slice[i₂]'hi₂).s = rightChild nba c j₂ x := hg₂
  have ha_eq : a = i₁ :=
    prune_slice_set_injective (step nba c x) (step_pairwise_disjoint nba c x)
      a i₁ ha hi₁ (hra.trans hg₁'.symm)
  have hb_eq : b = i₂ :=
    prune_slice_set_injective (step nba c x) (step_pairwise_disjoint nba c x)
      b i₂ hb hi₂ (hrb.trans hg₂'.symm)
  omega


/-! ## Rank absorption: a later empty's rank is dominated by a surviving entry -/
/-- `List.minD d l ≤ r` for any `d` when `r ∈ l` (nonempty lists are
    default-independent). -/
lemma List.minD_le_of_mem_gen (d : ℕ) (l : List ℕ) (r : ℕ) (hr : r ∈ l) :
    List.minD d l ≤ r := by
  cases l with
  | nil => exact absurd hr (by simp)
  | cons x xs =>
    exact List.minD_le_of_mem d (x :: xs) r hr

/-- `sliceRev` grows along `pruneWalk` (new emissions are prepended). -/
lemma sliceRev_subset_pruneWalk (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) :
    ac.sliceRev ⊆ (pruneWalk l held tr ac).sliceRev := by
  induction l generalizing held tr ac with
  | nil =>
    simp only [pruneWalk]
    cases held with
    | none => simp
    | some h =>
      show ac.sliceRev ⊆ (⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev)
      intro x hx
      exact List.mem_cons_of_mem _ hx
  | cons e rest ih =>
    simp only [pruneWalk]
    by_cases he : e.s.Nonempty
    · rw [if_pos he]
      cases held with
      | none => exact ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat }
      | some h =>
        have h1 := ih (some e) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat }
        intro x hx
        exact h1 (List.mem_cons_of_mem _ hx)
    · rw [if_neg he]
      exact ih held (e.r :: tr) { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat }

/-- **Trailing absorption:** if `r ∈ tr` while a non-empty `h` is held, then
    eventually an emitted entry has rank `≤ r` (namely, `h`'s consolidated
    rank `min(h.r :: tr) ≤ r`). -/
lemma pruneWalk_trailing_absorbed (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q) (r : ℕ)
    (hr : r ∈ tr) :
    ∃ x ∈ (pruneWalk l (some h) tr ac).sliceRev.reverse, x.r ≤ r := by
  induction l generalizing h tr ac with
  | nil =>
    simp only [pruneWalk]
    refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, by simp, ?_⟩
    exact List.minD_le_of_mem_gen h.r (h.r :: tr) r (List.mem_cons_of_mem _ hr)
  | cons e rest ih =>
    simp only [pruneWalk]
    by_cases he : e.s.Nonempty
    · rw [if_pos he]
      refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, ?_, ?_⟩
      · have hsub := sliceRev_subset_pruneWalk rest (some e) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat }
        exact List.mem_reverse.mpr (hsub (List.mem_cons_self))
      · exact List.minD_le_of_mem_gen h.r (h.r :: tr) r (List.mem_cons_of_mem _ hr)
    · rw [if_neg he]
      exact ih h (e.r :: tr) { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat } (List.mem_cons_of_mem _ hr)

/-- **Absorption with a held non-empty entry:** walking `l` holding a non-empty
    entry, any empty `e_b ∈ l` gets its rank dominated by a surviving entry. -/
lemma pruneWalk_absorb_after_nonempty (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q) (e_b : PreEntry Q)
    (hne_h : h.s.Nonempty) (hne_b : ¬ e_b.s.Nonempty) (heb : e_b ∈ l) :
    ∃ x ∈ (pruneWalk l (some h) tr ac).sliceRev.reverse, x.r ≤ e_b.r := by
  induction l generalizing h tr ac with
  | nil =>
    exact absurd heb (by simp)
  | cons e rest ih =>
    rcases List.mem_cons.mp heb with rfl | htl
    · -- e = e_b (empty): absorbed into trailing; held stays h.
      simp only [pruneWalk]
      rw [if_neg hne_b]
      exact pruneWalk_trailing_absorbed rest h (e_b.r :: tr)
        { ac with ranksAtEmpty := e_b.r :: ac.ranksAtEmpty, imgAlphaHat := e_b.r :: ac.imgAlphaHat }
        e_b.r (List.mem_cons_self)
    · -- e_b ∈ rest: walk one step, then recurse.
      simp only [pruneWalk]
      by_cases he : e.s.Nonempty
      · rw [if_pos he]
        exact ih e [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat } he htl
      · rw [if_neg he]
        exact ih h (e.r :: tr) { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat } hne_h htl

/-- **Absorption with a non-empty entry to the left (red-rank elimination):**
    walking `front ++ e_b :: back` where `front` contains a non-empty entry,
    the empty `e_b`'s rank is dominated by some surviving entry. This is the
    key fact that closes the red case: a non-empty entry to the left of an
    empty one forces the empty's rank to be absorbed (never purely red). -/
lemma pruneWalk_absorb_of_later_empty (front back : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) (e_b : PreEntry Q)
    (hne_b : ¬ e_b.s.Nonempty)
    (hfront : ∃ x ∈ front, x.s.Nonempty) :
    ∃ x ∈ (pruneWalk (front ++ e_b :: back) held tr ac).sliceRev.reverse, x.r ≤ e_b.r := by
  induction front generalizing held tr ac with
  | nil =>
    obtain ⟨x, hx, -⟩ := hfront
    exact absurd hx (by simp)
  | cons f rest ih =>
    simp only [List.cons_append, pruneWalk]
    by_cases hf : f.s.Nonempty
    · rw [if_pos hf]
      cases held with
      | none =>
        exact pruneWalk_absorb_after_nonempty (rest ++ e_b :: back) f []
          { ac with imgAlphaHat := f.r :: ac.imgAlphaHat } e_b hf hne_b
          (List.mem_append_right _ (List.mem_cons_self))
      | some h =>
        exact pruneWalk_absorb_after_nonempty (rest ++ e_b :: back) f []
          { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := f.r :: ac.imgAlphaHat }
          e_b hf hne_b (List.mem_append_right _ (List.mem_cons_self))
    · rw [if_neg hf]
      have hfront' : ∃ x ∈ rest, x.s.Nonempty := by
        obtain ⟨x, hx, hxne⟩ := hfront
        rcases List.mem_cons.mp hx with rfl | h'
        · exact absurd hxne hf
        · exact ⟨x, h', hxne⟩
      exact ih held (f.r :: tr)
        { ac with ranksAtEmpty := f.r :: ac.ranksAtEmpty, imgAlphaHat := f.r :: ac.imgAlphaHat }
        hfront'

end classical
