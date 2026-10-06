import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.MacroState

/-!
# Modular transition layer (thesis `optimizations.tex` §1)

The parts of the modular construction that operate on the list representation
(`PreSlice`): per-tuple `prune` (det:402–429, opt:236–238), the per-tuple
`merge` (opt:246–249) and the global `normalize` (opt:250–251).  The state
types and `step`/`relocate` live in `MacroState.lean`.

Thesis references: `opt:NNN` = `optimizations.tex`, `det:NNN` =
`determinization.tex`.
-/

namespace LeanNbadet.Determinize

open Set Cslib Automata

namespace MComponent

/-- The component as a pre-slice — the list representation that `prune`,
    `mergeSlice` and their lemmas consume.  Entry `i` is `(Sᵢ, αᵢ)`. -/
def toPreSlice (c : MComponent Q poolSize) : PreSlice Q :=
  List.ofFn (fun i : Fin c.arity => (⟨c.sets i, (c.rank i).val⟩ : PreEntry Q))

@[simp] lemma toPreSlice_length (c : MComponent Q poolSize) :
    c.toPreSlice.length = c.arity := by
  simp [toPreSlice]

/-- Per-tuple `prune` (det:402–429; opt:236–238): consolidate the component's
    tuple and collect its green/red signal ranks and its (tuple-local)
    priority.  The global signals are the unions of these over the tuples
    (opt:238–244). -/
noncomputable def mPrune (c : MComponent Q poolSize) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] : PruneResult Q :=
  prune c.toPreSlice (dec := dec)

end MComponent

/-! ## Global rank shift (opt:250–251)

`normalize` in the modular construction renumbers *all* sets of the whole
macrostate order-preservingly (opt:250–251).  After per-tuple `prune` and
`merge` the rank values are still globally distinct, so the renumbering is
the map `rankShift ranks r = #{r' ∈ ranks | r' < r}` where `ranks` collects
all current rank values; applying it per tuple is the same as running
`normalize` on the concatenation, with no tie-breaking. -/

/-- Number of entries of `ranks` strictly below `r`. -/
def rankShift (ranks : List ℕ) (r : ℕ) : ℕ :=
  (ranks.filter fun x => decide (x < r)).length

/-- Filtering is monotone in the predicate. -/
lemma filter_length_mono {p q : ℕ → Bool} (h : ∀ x, p x = true → q x = true)
    (l : List ℕ) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (h a hp),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : q a = true
      · rw [List.filter_cons_of_pos hq, List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hq]
        exact ih

/-- A present element satisfying the predicate contributes at least one. -/
lemma filter_length_pos_of_mem {p : ℕ → Bool} {l : List ℕ} {x : ℕ}
    (hx : x ∈ l) (hp : p x = true) : 1 ≤ (l.filter p).length := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [List.filter_cons_of_pos hp, List.length_cons]; omega
    · by_cases ha : p a = true
      · rw [List.filter_cons_of_pos ha, List.length_cons]
        have := ih hx
        omega
      · rw [List.filter_cons_of_neg ha]
        exact ih hx

/-- Filter lengths split along a disjoint union of predicates. -/
lemma filter_or_length {p q : ℕ → Bool} {l : List ℕ}
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) :
    (l.filter (fun x => p x || q x)).length
      = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := hdisj a
    by_cases hp : p a = true
    · have hq : q a = false := by
        by_contra hq
        exact h ⟨hp, by simpa using hq⟩
      rw [List.filter_cons_of_pos (by simp [hp, hq]), List.filter_cons_of_pos hp,
        List.filter_cons_of_neg (by simp [hq])]
      simp only [List.length_cons]
      rw [ih]
      omega
    · by_cases hq : q a = true
      · rw [List.filter_cons_of_pos (by simp [hp, hq]),
          List.filter_cons_of_neg hp, List.filter_cons_of_pos hq]
        simp only [List.length_cons]
        rw [ih]
        omega
      · rw [List.filter_cons_of_neg (by simp [hp, hq]),
          List.filter_cons_of_neg hp, List.filter_cons_of_neg hq]
        exact ih

/-- **The shift is strictly increasing on present ranks.** -/
lemma rankShift_lt_of_lt_of_mem {ranks : List ℕ} {r r' : ℕ}
    (hr : r ∈ ranks) (h : r < r') : rankShift ranks r < rankShift ranks r' := by
  have hpoint : ∀ x : ℕ,
      (decide (x < r) || decide (r ≤ x ∧ x < r')) = decide (x < r') := by
    intro x
    by_cases h1 : x < r
    · have h2 : x < r' := Nat.lt_trans h1 h
      simp [h1, h2]
    · by_cases hc : r ≤ x ∧ x < r'
      · simp [h1, hc.1, hc.2]
      · have h2 : ¬ x < r' := by
          intro hx
          exact hc ⟨Nat.le_of_not_lt h1, hx⟩
        simp [h1, h2]
  have hdisj : ∀ x : ℕ,
      ¬ (decide (x < r) = true ∧ decide (r ≤ x ∧ x < r') = true) := by
    intro x hx
    have h1 : x < r := of_decide_eq_true hx.1
    have h2 : r ≤ x := (of_decide_eq_true hx.2).1
    omega
  have hq : (fun x : ℕ => decide (r ≤ x ∧ x < r')) r = true := by
    simp [h]
  calc rankShift ranks r
      = (ranks.filter (fun x => decide (x < r))).length := rfl
    _ < (ranks.filter (fun x => decide (x < r))).length + 1 := Nat.lt_succ_self _
    _ ≤ (ranks.filter (fun x => decide (x < r) || decide (r ≤ x ∧ x < r'))).length := by
        rw [filter_or_length hdisj]
        have := filter_length_pos_of_mem (p := fun x : ℕ => decide (r ≤ x ∧ x < r')) hr hq
        omega
    _ = (ranks.filter (fun x => decide (x < r'))).length :=
        congrArg List.length (List.filter_congr (fun x _ => hpoint x))

/-- **The shift is injective on present ranks** (trichotomy + strict increase). -/
lemma rankShift_inj_of_mem {ranks : List ℕ} {r r' : ℕ}
    (hr : r ∈ ranks) (hr' : r' ∈ ranks) (h : rankShift ranks r = rankShift ranks r') :
    r = r' := by
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (rankShift_lt_of_lt_of_mem hr hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (rankShift_lt_of_lt_of_mem hr' hgt))

/-- **The shifted rank fits the new pool.** -/
lemma rankShift_lt_length {ranks : List ℕ} {r : ℕ} (hr : r ∈ ranks) :
    rankShift ranks r < ranks.length := by
  induction ranks with
  | nil => simp at hr
  | cons a t ih =>
    rw [List.mem_cons] at hr
    rcases hr with rfl | hr
    · rw [rankShift, List.filter_cons_of_neg (by simp)]
      have := List.length_filter_le (fun x => decide (x < r)) t
      simp only [List.length_cons]
      omega
    · by_cases ha : a < r
      · rw [rankShift, List.filter_cons_of_pos (by simp [ha])]
        have := ih hr
        rw [rankShift] at this
        simp only [List.length_cons]
        omega
      · rw [rankShift, List.filter_cons_of_neg (by simp [ha])]
        have := ih hr
        rw [rankShift] at this
        simp only [List.length_cons]
        omega

end LeanNbadet.Determinize
