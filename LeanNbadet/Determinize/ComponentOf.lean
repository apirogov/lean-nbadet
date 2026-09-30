import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.PruneFacts
import Cslib.Computability.Automata.NA.Basic

/-!
# Closing the loop: `preSliceToComponent` (det:445), `msComponentTransition`,
`transSliceM`, the initial state, and the priority-parity lemmas (det:428–429).

Extracted from `Pipeline.lean` (the WP-R split).  No statement changes —
pure moves; see PLAN.md § WP-R for the module map.
-/

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

section classical
attribute [local instance] Classical.propDecidable

/-! ## Tree-preserving `preSliceToComponent` (uses `.r` as the rank) -/

/-- **Tree-preserving `preSliceToComponent`:** build a `Component` from a
    (normalized) pre-slice, using the slice's `.r` field as the rank (NOT `id`).
    This preserves the rank tree: `parent i = nearest j > i with rank j < rank i`
    is non-trivial whenever the ranks are not in increasing order, so `rankProfile`
    is a multi-element rank-tree path (the structure the thesis's monotonicity
    needs).

    Requires `h_inj` (ranks pairwise distinct) and `h_lt` (ranks fit in `Fin ps.length`);
    `preSliceToComponent_normalize` supplies these from the `normalize` lemmas. -/
def preSliceToComponent (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length) :
    Component Q ps.length :=
  { arity := ps.length
    arity_pos := hpos
    sets := fun i => (ps.get i).s
    rank := fun i => ⟨(ps.get i).r, h_lt i⟩
    rank_injective := by
      intro i j h
      by_contra hne
      have h_r : (ps.get i).r = (ps.get j).r := by
        have hval := congrArg Fin.val h
        simpa using hval
      exact h_inj i j hne h_r
    disjoint := hdj
    nonempty := hne }

/-- Convenience: `preSliceToComponent` specialized to `normalize ps`'s output,
    supplying `h_inj`/`h_lt` from `normalize_rank_injective`/`_rank_lt_length`.
    Used by `msComponentTransition` (R3). -/
def preSliceToComponent_normalize (ps : PreSlice Q) (hpos : 0 < (normalize ps).length)
    (hne : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).s.Nonempty)
    (hdj : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s) :
    Component Q (normalize ps).length :=
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  preSliceToComponent (normalize ps) hpos hne hdj
    (fun i j hij => by
      have hi : i.1 < ps.length := hlen ▸ i.2
      have hj : j.1 < ps.length := hlen ▸ j.2
      have hne_val : i.1 ≠ j.1 := by intro heq; exact hij (Fin.eq_of_val_eq heq)
      have h := normalize_rank_injective ps i.1 j.1 hi hj hne_val
      simp only [List.get_eq_getElem] at h ⊢
      exact h)
    (fun i => by
      have hi : i.1 < ps.length := hlen ▸ i.2
      have h := normalize_rank_lt_length ps i.1 hi
      simp only [List.get_eq_getElem] at h ⊢
      omega)
/-- `preSliceToComponent`'s `rank i = (ps.get i).r` (the slice's `.r` field), as
    a `Fin ps.length`. -/
lemma preSliceToComponent_rank_eq (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length)
    (i : Fin ps.length) :
    ((preSliceToComponent ps hpos hne hdj h_inj h_lt).rank i : ℕ) = (ps.get i).r := by
  rfl

lemma preSliceToComponent_parent_def (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length)
    (i : Fin ps.length) :
    (preSliceToComponent ps hpos hne hdj h_inj h_lt).parent i =
      if h : ∃ j : Fin ps.length, (i : ℕ) < j ∧ (ps.get j).r < (ps.get i).r ∧
              ∀ k : Fin ps.length, (i : ℕ) < k → (k : ℕ) < j → (ps.get i).r ≤ (ps.get k).r
       then some (Classical.choose h) else none := by
  rfl



noncomputable def msComponentTransition (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    Component Q (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).length := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice
    omega
  -- Non-emptiness: prune_keeps_nonempty + mergeSlice_keeps_nonempty +
  -- normalize_keeps_nonempty.
  have h_prune : ∀ e ∈ (prune (step nba c x)).slice, e.s.Nonempty :=
    prune_keeps_nonempty (step nba c x)
  have h_mg_ne : ∀ e ∈ mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne), e.s.Nonempty :=
    mergeSlice_keeps_nonempty _ h_prune
  have h_norm : ∀ e ∈ normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne)), e.s.Nonempty :=
    normalize_keeps_nonempty _ h_mg_ne
  have hne' : ∀ i : Fin (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne))).length,
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne))).get i).s.Nonempty := fun i =>
    h_norm _ (List.get_mem _ i)
  -- Disjointness: step pairwise (extracted) + prune preserves (extracted) +
  -- mergeSlice pairwise (M1.3) + normalize preserves (order unchanged).
  have hdj : ∀ i j : Fin (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne))).length, i ≠ j →
      Disjoint ((normalize (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne))).get i).s
        ((normalize (mergeSlice (prune (step nba c x)).slice
          (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
            (prune (step nba c x)).green hne))).get j).s := by
    intro i j hij
    have hps_pair := step_pairwise_disjoint nba c x
    have hpr_pair := prune_slice_pairwise_disjoint (step nba c x) hps_pair
    have hmg_pair : (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne)).Pairwise
        (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
      mergeSlice_pairwise_disjoint _ hpr_pair
    have hns_pair : (normalize (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne))).Pairwise
        (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
      normalize_preserves_pairwise_s _ hmg_pair
    by_cases hlt : i < j
    · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair i j hlt
    · have this : j < i := by omega
      exact Disjoint.symm
        ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair j i this)
  show Component Q (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).length
  have hns_pos : 0 < (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne))).length := by
    rw [normalize_length, mergeSlice_length]
    omega
  exact preSliceToComponent_normalize (mergeSlice (prune (step nba c x)).slice
    (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
      (prune (step nba c x)).green hne)) hns_pos hne' hdj

/-- The merged-then-normalized transition slice (the WP-M pipeline tail:
    `normalize ∘ merge ∘ prune ∘ step`) — the slice the successor component
    is built from.  Named once so downstream statements stay short. -/
noncomputable def transSliceM (nba : NA.Buchi Q Symbol) [Fintype Q]
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) : PreSlice Q :=
  normalize (mergeSlice (prune (step nba c x)).slice
    (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
      (prune (step nba c x)).green
      (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))

/-! ## Initial state (det:445–446) -/

def initialComponent (startSet : Set Q) (hne : startSet.Nonempty) :
    Component Q 1 :=
  { arity := 1
    arity_pos := Nat.zero_lt_one
    sets := fun _ => startSet
    rank := fun _ => ⟨0, Nat.zero_lt_one⟩
    rank_injective := by
      intro i j h
      simp only at h
      exact Subsingleton.elim i j
    disjoint := by intro i j h; exact absurd (Subsingleton.elim i j) h
    nonempty := fun _ => hne }

/-! ### Pipeline invariants: priority parity (det:428–429) -/

/-- The priority is even iff the dominating rank is in the green set
    (det:428–429).

    `prune` computes priority as
        `if k ∈ G then 2*k else 2 * max 1 k - 1`
    where `G = img(α̃) ∩ ranksAtEmpty` and `k = (G ++ R).minD 1`. Both branches
    have the right parity for any natural `k`:
      - `2*k` is even for any `k`.
      - `2 * max 1 k - 1` is odd for any `k` (since `max 1 k ≥ 1`).
    So `Even priority ↔ k ∈ G`. -/
lemma priority_even_iff_green (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    Even (prune ps).priority ↔ (prune ps).domRank ∈ (prune ps).green := by
  -- Reduce `(prune ps).priority`, `.domRank`, `.green` via `simp only [prune]`.
  -- The let-bindings in `prune` reduce to a single shared `w`, `slice`,
  -- `imgAlphaTilde`, `G`, `R`, `A`, `k`. We then case-split on `k ∈ G`.
  simp only [prune]
  -- Build the relevant expression explicitly so we can reason about it.
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set slice := w.sliceRev.reverse with hslice
  set imgAlphaTilde := slice.map (·.r) with himg
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde) with hR
  set A := G ++ R with hA
  set k := A.minD (2 * Fintype.card Q + 1) with hk
  -- Goal now: Even (if A = [] then 2*(max rank+1)+1 else if k ∈ G then 2*k
  -- else 2*max 1 k - 1) ↔ k ∈ {n | n ∈ G}
  have h_even : ∀ n : ℕ, Even (2 * n) := fun n => ⟨n, by omega⟩
  have h_odd : ∀ n : ℕ, ¬ Even (2 * max 1 n - 1) := by
    intro n hn
    obtain ⟨m, hm⟩ := hn
    -- `2 * max 1 n - 1 = m + m` plus `max 1 n ≥ 1` gives a parity contradiction.
    have : max 1 n ≥ 1 := Nat.le_max_left 1 n
    omega
  have h_odd_big : ¬ Even (2 * (w.imgAlphaHat.foldl max 0 + 1) + 1) := by
    intro hn
    obtain ⟨m, hm⟩ := hn
    omega
  by_cases hAe : A = []
  · -- A = ∅: priority = 2*(max rank+1)+1 (odd); domRank = 1 ∉ G = ∅.
    have hG_nil : G = [] := by
      by_contra hne
      obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
      have hmem : g ∈ G ++ R := List.mem_append.mpr (Or.inl hg)
      rw [← hA, hAe] at hmem
      simp at hmem
    have hk1 : k = 2 * Fintype.card Q + 1 := by
      show List.minD (2 * Fintype.card Q + 1) A = 2 * Fintype.card Q + 1
      rw [hAe]
      rfl
    have hkG : ¬ (k ∈ G) := by
      rw [hk1, hG_nil]
      simp
    rw [hAe]
    simp only [ ↓reduceIte, Set.mem_setOf_eq]
    refine ⟨fun heven => absurd heven h_odd_big, fun h => absurd h hkG⟩
  · rw [if_neg hAe]
    by_cases hg : k ∈ G
    · -- k ∈ G: priority = 2*k (even). RHS = True.
      simp only [hg, ↓reduceIte, Set.mem_setOf_eq, iff_true]
      exact h_even k
    · -- k ∉ G: priority = 2 * max 1 k - 1 (odd). RHS = False.
      simp only [hg, ↓reduceIte, Set.mem_setOf_eq]
      refine ⟨fun heven => (h_odd k heven).elim, fun h => h.elim⟩

/-- **Priority lower bound (off the default):** if the dominating rank is not
    the `A = ∅` default `2|Q|+1`, then `priority ≥ 2 * domRank - 1`.
    From the formula: if green, `priority = 2*domRank ≥ 2*domRank - 1`;
    if red, `priority = 2*max 1 domRank - 1 ≥ 2*domRank - 1` (since `max 1 r ≥ r`).
    The `A = ∅` case is excluded by the hypothesis: there the dominating rank
    equals the default. -/
lemma priority_ge_2_domRank_minus_1 (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnd : (prune ps).domRank < 2 * Fintype.card Q + 1) :
    2 * (prune ps).domRank - 1 ≤ (prune ps).priority := by
  simp only [prune] at hnd ⊢
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  set A := G ++ R
  set k := A.minD (2 * Fintype.card Q + 1) with hk
  -- A = ∅ would force k = 2|Q|+1, contradicting hnd
  have hAne : ¬ (A = []) := by
    intro hAe
    rw [hAe] at hk
    have hkD : k = 2 * Fintype.card Q + 1 := hk
    exact absurd hkD (by omega)
  rw [if_neg hAne]
  -- priority = if k ∈ G then 2*k else 2*max 1 k - 1
  -- Both cases ≥ 2*k - 1 (green: 2*k ≥ 2*k - 1; red: 2*max 1 k - 1 ≥ 2*k - 1)
  by_cases hg : k ∈ G
  · simp only [hg, ↓reduceIte]; omega
  · simp only [hg, ↓reduceIte]; omega

/-- **Priority upper bound (off the default):** if some rank is active
    (`green` or `red`), then `priority ≤ 2 * domRank + 1`.  From the formula:
    if green, `priority = 2*domRank ≤ 2*domRank + 1`; if red,
    `priority = 2*max 1 domRank - 1 ≤ 2*domRank + 1` (the `+ 1` covers the
    `domRank = 0` red case, where `2*max 1 0 - 1 = 1`).  The activity
    hypothesis excludes the `A = ∅` default branch. -/
lemma priority_le_two_domRank_add_one_of_active (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {r : ℕ} (hr : r ∈ (prune ps).green ∪ (prune ps).red) :
    (prune ps).priority ≤ 2 * (prune ps).domRank + 1 := by
  simp only [prune] at hr ⊢
  rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq] at hr
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  set A := G ++ R
  set k := A.minD (2 * Fintype.card Q + 1)
  have hAne : ¬ (A = []) := by
    intro hnil
    rcases hr with hr | hr
    · have hmem : r ∈ A := List.mem_append_left _ hr
      rw [hnil] at hmem
      simp at hmem
    · have hmem : r ∈ A := List.mem_append_right _ hr
      rw [hnil] at hmem
      simp at hmem
  rw [if_neg hAne]
  by_cases hg : k ∈ G
  · simp only [hg, ↓reduceIte]
    exact le_trans (le_refl (2 * k)) (Nat.le_succ _)
  · simp only [hg, ↓reduceIte]
    omega

/-- **Green ranks are never red** (`G` and `R` are disjoint by construction:
    green ranks are in `img(α̃)`, red ranks are not). -/
lemma not_mem_red_of_mem_green (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {r : ℕ} (hr : r ∈ (prune ps).green) :
    r ∉ (prune ps).red := by
  simp only [prune] at hr ⊢
  rw [Set.mem_setOf_eq] at hr
  rw [Set.mem_setOf_eq]
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  intro hred
  have hmem : r ∈ imgAlphaTilde := List.mem_of_mem_filter hr
  exact of_decide_eq_true (List.mem_filter.mp hred).2 hmem

/-- **Red ranks are never green** (mirror of `not_mem_red_of_mem_green`). -/
lemma not_mem_green_of_mem_red (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {r : ℕ} (hred : r ∈ (prune ps).red) :
    r ∉ (prune ps).green := by
  simp only [prune] at hred ⊢
  rw [Set.mem_setOf_eq] at hred
  rw [Set.mem_setOf_eq]
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  intro hgreen
  have hmem : r ∈ imgAlphaTilde := List.mem_of_mem_filter hgreen
  exact of_decide_eq_true (List.mem_filter.mp hred).2 hmem

/-- **The dominating rank is active when any rank is red:** if `r ∈ red`
    then `A = G ++ R ≠ ∅`, so `domRank = minD A ∈ A = green ∪ red`. -/
lemma domRank_mem_green_or_red_of_red (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {r : ℕ} (hred : r ∈ (prune ps).red) :
    (prune ps).domRank ∈ (prune ps).green ∪ (prune ps).red := by
  simp only [prune] at hred ⊢
  rw [Set.mem_setOf_eq] at hred
  rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq]
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  set A := G ++ R
  set k := A.minD (2 * Fintype.card Q + 1)
  have hAne : A ≠ [] := by
    intro hnil
    have hmem : r ∈ A := List.mem_append_right _ hred
    rw [hnil] at hmem
    simp at hmem
  cases hA : A with
  | nil => exact absurd hA hAne
  | cons x xs =>
    have hmem : List.minD (2 * Fintype.card Q + 1) A ∈ A := by
      rw [hA]
      exact List.minD_mem (d := 2 * Fintype.card Q + 1) (x := x) xs
    rcases List.mem_append.mp hmem with hG | hR
    · exact Or.inl hG
    · exact Or.inr hR

/-- **Priority in the red case:** if the dominating rank is red, then
    `priority = 2 * max 1 domRank - 1` (odd).  The membership excludes the
    `A = ∅` default and the green branch. -/
lemma priority_eq_of_domRank_red (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hred : (prune ps).domRank ∈ (prune ps).red) :
    (prune ps).priority = 2 * max 1 (prune ps).domRank - 1 := by
  simp only [prune] at hred ⊢
  rw [Set.mem_setOf_eq] at hred
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  set A := G ++ R
  set k := A.minD (2 * Fintype.card Q + 1)
  have hAne : ¬ (A = []) := by
    intro hnil
    have hmem : k ∈ A := List.mem_append_right _ hred
    rw [hnil] at hmem
    simp at hmem
  have hkG : k ∉ G := by
    intro hg
    have hmem : k ∈ imgAlphaTilde := List.mem_of_mem_filter hg
    exact of_decide_eq_true (List.mem_filter.mp hred).2 hmem
  rw [if_neg hAne]
  simp only [hkG, ↓reduceIte]

/-- **Priority = 2*domRank when green.** -/
lemma priority_eq_2_domRank_of_green (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hgreen : (prune ps).domRank ∈ (prune ps).green) :
    (prune ps).priority = 2 * (prune ps).domRank := by
  simp only [prune]
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  set A := G ++ R
  set k := A.minD (2 * Fintype.card Q + 1)
  have hk : k ∈ G := hgreen
  have hAe : ¬ (A = []) := by
    intro hnil
    have hmem : k ∈ G ++ R := List.mem_append.mpr (Or.inl hk)
    rw [show G ++ R = A from rfl, hnil] at hmem
    simp at hmem
  rw [if_neg hAe]
  simp only [hk, ↓reduceIte]


/-- **A = ∅ priority floor (thesis det:426–428 convention):** when both green
    and red are empty, the active-rank list is empty and the priority is
    `2*(max step rank + 1) + 1 ≥ 3` — strictly above every `2k` with `k ≤ 1`
    (the only `k` compatible with `domRank = minD 1 ∅ = 1` under
    `hdomrank_ge_k`).  Discharges the A = ∅ edge of the k-never-red argument
    by arithmetic. -/
lemma three_le_priority_of_green_red_empty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hgreen : (prune ps).green = ∅) (hred : (prune ps).red = ∅) :
    3 ≤ (prune ps).priority := by
  simp only [prune]
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set G := w.sliceRev.reverse.map (·.r) |>.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ w.sliceRev.reverse.map (·.r)) with hR
  have hG_nil : G = [] := by
    by_contra hne
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
    have hg' : g ∈ (prune ps).green := hg
    rw [hgreen] at hg'
    exact absurd hg' (Set.notMem_empty g)
  have hR_nil : R = [] := by
    by_contra hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil R hne
    have hr' : r ∈ (prune ps).red := hr
    rw [hred] at hr'
    exact absurd hr' (Set.notMem_empty r)
  show 3 ≤ (if G ++ R = [] then 2 * (w.imgAlphaHat.foldl max 0 + 1) + 1
      else _)
  rw [show G ++ R = [] from by rw [hG_nil, hR_nil]; rfl]
  simp only [if_true]
  omega

/-- **`slice.length = ps.length` when `red = ∅`:** if no rank disappears,
    then every step rank survives as some pruned rank (`img α̂ ⊆ img α̃` as
    sets), the toFinset cards satisfy `ps.length ≤ slice.length`, and the
    prune-walk only emits non-empty entries (`slice.length ≤ ps.length`). -/
lemma slice_length_eq_of_red_empty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnodup : (ps.map (·.r)).Nodup)
    (hred : (prune ps).red = ∅) :
    (prune ps).slice.length = ps.length := by
  have hsub : ∀ r ∈ ps.map (·.r), r ∈ (prune ps).slice.map (·.r) := by
    intro r hr
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp hr
    subst he_r
    have h_in_hat : e.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat :=
      imgAlphaHat_mem_of_mem ps e he_mem
    by_contra h_not
    have h_in_red : e.r ∈ (prune ps).red := (red_iff ps e.r).mpr ⟨h_in_hat, h_not⟩
    rw [hred] at h_in_red
    exact absurd h_in_red (Set.notMem_empty _)
  -- Cardinality comparison.
  have h_card_le : (ps.map (·.r)).toFinset.card ≤
      ((prune ps).slice.map (·.r)).toFinset.card := by
    apply Finset.card_le_card
    intro r hr
    rw [List.mem_toFinset] at hr ⊢
    exact hsub r hr
  rw [List.toFinset_card_of_nodup hnodup] at h_card_le
  have h_nodupsli : ((prune ps).slice.map (·.r)).Nodup := prune_ranks_nodup ps hnodup
  rw [List.toFinset_card_of_nodup h_nodupsli] at h_card_le
  simp only [List.length_map] at h_card_le
  -- slice.length ≤ ps.length via the sets-map characterization.
  have h_len_le : (prune ps).slice.length ≤ ps.length := by
    have hmap := prune_slice_map_s_eq_filter_nonempty ps
    have h1 : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
      have := congrArg List.length hmap
      rwa [List.length_map, List.length_map] at this
    rw [h1]
    exact List.length_filter_le _ _
  omega

/-- **The locate pair:** `green = ∅ ∧ red = ∅` implies every pre-slice entry is
    non-empty, i.e. the prune removed nothing (used card-free; the exact
    doubling comes via `step_length`). -/
lemma all_nonempty_of_red_empty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnodup : (ps.map (·.r)).Nodup)
    (hred : (prune ps).red = ∅) :
    (ps.filter (·.s.Nonempty)).length = ps.length := by
  have h := slice_length_eq_of_red_empty ps hnodup hred
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have h1 : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
    have := congrArg List.length hmap
    rwa [List.length_map, List.length_map] at this
  omega

/-- **Every `step` rank is `< poolSize + arity`:** the fresh left-child ranks
    are `poolSize + n` with `n < arity`, and the original component ranks are
    `< poolSize`. Used to bound the dominating rank (WP-D). -/
lemma mem_step_rank_lt {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ step nba c x) :
    e.r < poolSize + c.arity := by
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_lt : n < c.arity := List.mem_range.mp hn_mem
  rw [dif_pos hn_lt] at hn_in
  simp only [List.mem_cons] at hn_in
  rcases hn_in with rfl | h
  · show poolSize + n < poolSize + c.arity
    omega
  · rcases h with rfl | h
    · show ((c.rank ⟨n, hn_lt⟩ : Fin poolSize) : ℕ) < poolSize + c.arity
      have := (c.rank ⟨n, hn_lt⟩).isLt
      omega
    · cases h

/-- **`ranksAtEmpty ⊆ imgAlphaHat`:** the walk records every entry's rank in
    `imgAlphaHat`, so anything recorded as marking an empty set is a step rank. -/
lemma ranksAtEmpty_mem_imgAlphaHat (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty) :
    r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat := by
  have h : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      (∀ x ∈ ac.ranksAtEmpty, x ∈ ac.imgAlphaHat) →
      r ∈ (pruneWalk l held tr ac).ranksAtEmpty →
      r ∈ (pruneWalk l held tr ac).imgAlphaHat := by
    intro l held tr ac hacc
    induction l generalizing held tr ac with
    | nil =>
      intro hr'
      cases held with
      | none => exact hacc r hr'
      | some e => exact hacc r hr'
    | cons e rest ih =>
      intro hr'
      simp only [pruneWalk] at hr' ⊢
      by_cases hne : e.s.Nonempty
      · rw [if_pos hne] at hr' ⊢
        cases held with
        | none =>
          exact ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat }
            (fun x hx => List.mem_cons_of_mem _ (hacc x hx)) hr'
        | some hh =>
          exact ih (some e) [] { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat }
            (fun x hx => List.mem_cons_of_mem _ (hacc x hx)) hr'
      · rw [if_neg hne] at hr' ⊢
        exact ih held (e.r :: tr) { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat }
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hacc x hx')) hr'
  exact h ps none [] ⟨[], [], []⟩ (fun x hx => by simp at hx) hr

/-- **Every active rank is a step rank:** green and red ranks are
    `< poolSize + arity` (WP-D factoring).  Green ranks lie in `ranksAtEmpty`
    (hence in `img(α̂)` via `ranksAtEmpty_mem_imgAlphaHat`); red ranks lie in
    `img(α̂) \ img(α̃)` directly; both are step-entry ranks, bounded by
    `mem_step_rank_lt`. -/
lemma active_rank_lt_step (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (v : ℕ) (hv : v ∈ (prune (step nba c x)).green ∨ v ∈ (prune (step nba c x)).red) :
    v < poolSize + c.arity := by
  set ps := step nba c x with hps
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  rcases hv with hv | hv
  · obtain ⟨_, h_rae⟩ := (green_iff_in_slice_and_ranksAtEmpty ps v).mp hv
    have hhat := ranksAtEmpty_mem_imgAlphaHat ps v h_rae
    obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v hhat
    rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem
  · -- v ∈ red = {n | n ∈ R-list} with R-list = imgAlphaHat.filter …
    have hmem : v ∈ w.imgAlphaHat := by
      have hR : v ∈ (w.imgAlphaHat.filter (· ∉ w.sliceRev.reverse.map (·.r))) := by
        have hset : v ∈ {n : ℕ | n ∈ w.imgAlphaHat.filter (· ∉ w.sliceRev.reverse.map (·.r))} := hv
        exact hset
      exact (List.mem_filter.mp hR).1
    obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v hmem
    rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem

/-- **At an `A = ∅` step the priority exceeds `2 · poolSize`:** with no active
    rank the priority takes the `A = ∅` branch `2·(max img(α̂)+1)+1`, and the
    left-child rank `poolSize + 0` appears in `img(α̂)` unconditionally
    (`imgAlphaHat` records every pre-slice rank).  Feeds GOAL-2's `A = ∅`
    case via `k ≤ poolSize`. -/
lemma priority_gt_double_poolSize_of_A_empty (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hG : (prune (step nba c x)).green = ∅)
    (hR : (prune (step nba c x)).red = ∅) :
    2 * poolSize < (prune (step nba c x)).priority := by
  set ps := step nba c x with hps
  simp only [prune]
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set G := w.sliceRev.reverse.map (·.r) |>.filter (· ∈ w.ranksAtEmpty) with hG_eq
  set R := w.imgAlphaHat.filter (· ∉ w.sliceRev.reverse.map (·.r)) with hR_eq
  have hG_nil : G = [] := by
    by_contra hne
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
    have hg' : g ∈ (prune ps).green := hg
    rw [hG] at hg'
    exact absurd hg' (Set.notMem_empty g)
  have hR_nil : R = [] := by
    by_contra hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil R hne
    have hr' : r ∈ (prune ps).red := hr
    rw [hR] at hr'
    exact absurd hr' (Set.notMem_empty r)
  -- the LC(0) rank is in img(α̂) (every pre-slice rank is recorded)
  have hlc0 : ⟨leftChild nba c ⟨0, c.arity_pos⟩ x, (poolSize + 0 : ℕ)⟩ ∈ ps :=
    leftChild_rank_is_fresh nba c ⟨0, c.arity_pos⟩ x
  have hmem : (poolSize + 0 : ℕ) ∈ w.imgAlphaHat :=
    imgAlphaHat_mem_of_mem ps _ hlc0
  have hmax : poolSize ≤ w.imgAlphaHat.foldl max 0 := by
    have := foldl_max_ge_of_mem _ (poolSize + 0) hmem 0
    omega
  -- the priority takes the A = ∅ branch
  show 2 * poolSize < (if G ++ R = [] then 2 * (w.imgAlphaHat.foldl max 0 + 1) + 1
    else _)
  rw [show G ++ R = [] from by rw [hG_nil, hR_nil]; rfl]
  simp only [if_true]
  omega

/-- **The dominating rank is bounded by `poolSize + arity` when some rank is
    red** (a red rank is active and `< poolSize + arity`; the dominating rank
    is at most every active rank). -/
lemma domRank_le_poolSize_plus_arity_of_red_ne (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hR : (prune (step nba c x)).red ≠ ∅) :
    (prune (step nba c x)).domRank ≤ poolSize + c.arity := by
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hR
  have hvlt := active_rank_lt_step nba c x v (Or.inr hv)
  have hle := domRank_le_of_red (step nba c x) v hv
  omega

/-- **The dominating rank is bounded by `poolSize + arity`, unless it is the
    `A = ∅` default** (WP-D: the dominating-rank sequence takes finitely many
    values). If some rank is active, `min A ∈ A` and every active rank is a
    step rank (via `imgAlphaHat`); if `A = ∅`, the dominating rank is the
    default `2|Q|+1`. -/
lemma domRank_le_poolSize_plus_arity (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune (step nba c x)).domRank ≤ poolSize + c.arity ∨
      (prune (step nba c x)).domRank = 2 * Fintype.card Q + 1 := by
  set ps := step nba c x with hps
  have hpool_pos : 1 ≤ poolSize := by
    have := (c.rank ⟨0, c.arity_pos⟩).isLt
    omega
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set imgT := w.sliceRev.reverse.map (·.r) with himgT
  set G := imgT.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ imgT) with hR
  have hdom_eq : (prune ps).domRank = List.minD (2 * Fintype.card Q + 1) (G ++ R) := rfl
  rw [hdom_eq]
  by_cases hnil : G ++ R = []
  · rw [hnil]
    exact Or.inr rfl
  · obtain ⟨a, ta, hA⟩ : ∃ a ta, G ++ R = a :: ta := by
      cases h : G ++ R with
      | nil => exact absurd h hnil
      | cons a ta => exact ⟨a, ta, rfl⟩
    rw [hA]
    have hmin_mem : List.minD 1 (a :: ta) ∈ a :: ta := List.minD_mem ta
    have hmemA : List.minD 1 (a :: ta) ∈ G ++ R := by rw [hA]; exact hmin_mem
    have hbound : ∀ v ∈ G ++ R, v < poolSize + c.arity := by
      intro v hv
      rcases List.mem_append.mp hv with hG_v | hR_v
      · rw [hG, List.mem_filter] at hG_v
        have hhat := ranksAtEmpty_mem_imgAlphaHat ps v (of_decide_eq_true hG_v.2)
        obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v hhat
        rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem
      · rw [hR, List.mem_filter] at hR_v
        obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v hR_v.1
        rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem
    have hmin_eq : List.minD (2 * Fintype.card Q + 1) (a :: ta)
        = List.minD 1 (a :: ta) := rfl
    have := hbound (List.minD 1 (a :: ta)) hmemA
    refine Or.inl ?_
    omega

end classical

end LeanNbadet.Determinize
