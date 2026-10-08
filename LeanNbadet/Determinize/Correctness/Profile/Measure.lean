/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Profile.Monotone

/-!
# Profile theory: the `profileRank` well-founded measure

The base-(M+2) lexicographic embedding `profileRank` and `profileLT_rank`
(`profileLT a b → profileRank a < profileRank b`), plus bounded sequence
stabilization (`aux_anti_bounded_stabilizes`,
`frequently_le_min_eventually_ge`).

## Contents
- `profileRank`, `foldl_lex_mono`, `profileLT_rank`, `profileRank_bound`.
- `aux_anti_bounded_stabilizes`, `frequently_le_min_eventually_ge`.

Thesis: the profile measure behind the soundness seam (det:1454–1496).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

attribute [local instance] Classical.propDecidable

/-! ## Auxiliary: a finite-list measure making `profileLT` well-founded -/

/-- Pad a list to length `maxLen` with `maxVal + 1`, then encode as a natural
    number in base `maxVal + 2`. For lists `L` with `|L| ≤ maxLen` and
    elements `≤ maxVal`, this gives a number in `{0, …, (maxVal+2)^maxLen − 1}`.

    Key property (see `profileLT_rank`): `profileLT a b → profileRank a < profileRank b`
    (whenever both lists satisfy the bounds). This is because `profileLT` is
    lex-order on the **padded** lists (the padding value `maxVal + 1` is
    strictly greater than any real element, so a "longer-on-tie" list — which
    has fewer padding slots — sorts strictly smaller). -/
def profileRank (maxLen maxVal : ℕ) (L : List ℕ) : ℕ :=
  let pad := L ++ List.replicate (maxLen - L.length) (maxVal + 1)
  pad.foldl (fun acc x => acc * (maxVal + 2) + x) 0

/-- Lex-monotonicity of the base-`B` foldl encoding: for bounded,
    equal-length lists, `List.Lex (· < ·)` implies strict encoding order. -/
private lemma foldl_lex_mono (B : ℕ) : ∀ (padA padB : List ℕ),
    padA.length = padB.length →
    (∀ x ∈ padA, x < B) → (∀ x ∈ padB, x < B) →
    List.Lex (· < ·) padA padB →
    padA.foldl (fun acc x => acc * B + x) 0 < padB.foldl (fun acc x => acc * B + x) 0 := by
  have h_foldl_init : ∀ (init : ℕ) (L : List ℕ),
      L.foldl (fun acc x => acc * B + x) init =
        init * B ^ L.length + L.foldl (fun acc x => acc * B + x) 0 := by
    intro init L
    induction L generalizing init with
    | nil => simp only [List.foldl_nil, List.length_nil, Nat.pow_zero]; omega
    | cons x L' ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
      have h1 := ih (init * B + x)
      have h2 := ih x
      rw [h1, h2, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm B (B ^ L'.length),
          ← Nat.mul_assoc, Nat.add_assoc]
  -- (3) lex-monotonicity (the head-strict case is the key step).
  have h_lex_strict : ∀ (a₀ b₀ : ℕ) (la lb : List ℕ),
      a₀ < b₀ → a₀ < B → (∀ x ∈ la, x < B) → (∀ x ∈ lb, x < B) →
      la.length = lb.length →
      (a₀ :: la).foldl (fun acc x => acc * B + x) 0 <
        (b₀ :: lb).foldl (fun acc x => acc * B + x) 0 := by
    intro a₀ b₀ la lb ha₀b₀ ha₀ hla hlb hlen
    -- Peel off the heads: (a₀ :: la).foldl f 0 = la.foldl f a₀ = a₀*B^|la| + enc(la).
    rw [List.foldl_cons, List.foldl_cons]
    simp only [Nat.zero_mul, Nat.zero_add]
    have h_la : la.foldl (fun acc x => acc * B + x) a₀ =
        a₀ * B ^ la.length + la.foldl (fun acc x => acc * B + x) 0 := h_foldl_init a₀ la
    have h_lb : lb.foldl (fun acc x => acc * B + x) b₀ =
        b₀ * B ^ lb.length + lb.foldl (fun acc x => acc * B + x) 0 := h_foldl_init b₀ lb
    rw [h_la, h_lb]
    -- Bounded encodings of la, lb (same proof as profileRank_bound).
    have hgen : ∀ (init : ℕ) (M : List ℕ), (∀ x ∈ M, x < B) →
        M.foldl (fun acc x => acc * B + x) init < (init + 1) * B ^ M.length := by
      intro init M
      induction M generalizing init with
    | nil => simp [List.foldl]
    | cons y M' ih =>
        intro h
        rw [List.foldl_cons]
        have hy : y < B := h y (List.mem_cons.mpr (Or.inl rfl))
        have hM' : ∀ x ∈ M', x < B := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
        have hih := ih (init * B + y) hM'
        apply lt_of_lt_of_le hih
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (B ^ M'.length) B, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (B ^ M'.length) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have h_enc_la : la.foldl (fun acc x => acc * B + x) 0 < B ^ la.length := by
      have := hgen 0 la hla; simpa [Nat.zero_add] using this
    have h_enc_lb : lb.foldl (fun acc x => acc * B + x) 0 < B ^ lb.length := by
      have := hgen 0 lb hlb; simpa [Nat.zero_add] using this
    rw [← hlen] at h_enc_lb ⊢
    calc a₀ * B ^ la.length + la.foldl (fun acc x => acc * B + x) 0
        < a₀ * B ^ la.length + B ^ la.length := Nat.add_lt_add_left h_enc_la _
      _ = (a₀ + 1) * B ^ la.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ b₀ * B ^ la.length := Nat.mul_le_mul_right _ (by omega)
      _ ≤ b₀ * B ^ la.length + lb.foldl (fun acc x => acc * B + x) 0 := by omega
  intro padA padB hlen hbdA hbdB hlex
  revert hlen hbdA hbdB
  induction hlex with
  | nil =>
    rintro hlen _ _
    simp at hlen
  | rel hlt =>
    rintro hlen hbdA hbdB
    exact h_lex_strict _ _ _ _ hlt
      (hbdA _ (List.mem_cons.mpr (Or.inl rfl)))
      (fun x hx => hbdA x (List.mem_cons.mpr (Or.inr hx)))
      (fun x hx => hbdB x (List.mem_cons.mpr (Or.inr hx)))
      (by simp only [List.length_cons] at hlen; omega)
  | @cons a la lb h ih =>
    rintro hlen hbdA hbdB
    have hlen' : la.length = lb.length := by
      have : (a :: la).length = (a :: lb).length := hlen
      simp only [List.length_cons] at this
      omega
    have hbdA' : ∀ x ∈ la, x < B := fun x hx => hbdA x (List.mem_cons.mpr (Or.inr hx))
    have hbdB' : ∀ x ∈ lb, x < B := fun x hx => hbdB x (List.mem_cons.mpr (Or.inr hx))
    have hih' := ih hlen' hbdA' hbdB'
    rw [List.foldl_cons, Nat.zero_mul, Nat.zero_add,
        show la.foldl (fun acc x => acc * B + x) a =
          a * B ^ la.length + la.foldl (fun acc x => acc * B + x) 0 from h_foldl_init a la,
        List.foldl_cons, Nat.zero_mul, Nat.zero_add,
        show lb.foldl (fun acc x => acc * B + x) a =
          a * B ^ lb.length + lb.foldl (fun acc x => acc * B + x) 0 from h_foldl_init a lb,
        hlen']
    exact Nat.add_lt_add_left hih' _

/-- `profileLT a b` implies `profileRank a < profileRank b` (for bounded lists).

    *Proof idea:* Padding `a` and `b` to length `maxLen` with the sentinel
    `maxVal + 1` strictly larger than any real element transforms `profileLT`
    into standard lex-order on the padded lists (case (a) lex-decrease is
    preserved; case (b) "longer on tie" becomes a lex-decrease at position
    `|b|`, where `pad a` has a real element but `pad b` has the sentinel).
    The base-`(maxVal+2)` foldl encoding is strictly monotone in lex-order
    on fixed-length lists with bounded elements (standard fact, see
    `encode_lt_of_lex`). -/
lemma profileLT_rank (maxLen maxVal : ℕ) {a b : List ℕ}
    (hlt : profileLT a b) (ha : a.length ≤ maxLen) (hb : b.length ≤ maxLen)
    (hae : ∀ x ∈ a, x ≤ maxVal) (hbe : ∀ x ∈ b, x ≤ maxVal) :
    profileRank maxLen maxVal a < profileRank maxLen maxVal b := by
  -- *Proof.* We use three facts about the base-`(maxVal+2)` foldl encoding:
  --   (1) init-factors-out: `L.foldl f init = init * B^|L| + L.foldl f 0`.
  --   (2) bounded encoding: `L.foldl f 0 < B^|L|` for elements < B
  --       (this is `profileRank_bound.h_gen` from the previous lemma).
  --   (3) lex-monotonicity: for same-length lists with elements < B, the
  --       first-differing position `i` with `a[i] < b[i]` forces
  --       `encode(a) < encode(b)`.
  -- Combining: `profileLT a b` translates to `pad(a) <lex pad(b)` (case (a)
  -- directly, case (b) at position |b| where pad(b) has the sentinel), and
  -- lex-monotonicity gives `encode(pad a) < encode(pad b)`.
  set B := maxVal + 2 with hB_def
  have hB_pos : 0 < B := by omega
  -- (1) init-factors-out.
  -- Now: convert `profileLT a b` to `List.Lex (· < ·) (padA) (padB)`, then apply h_lex_mono.
  -- Pad a and b.
  set padA := a ++ List.replicate (maxLen - a.length) (maxVal + 1) with hpadA
  set padB := b ++ List.replicate (maxLen - b.length) (maxVal + 1) with hpadB
  -- padA, padB have length maxLen and elements < B = maxVal + 2.
  have hpadA_len : padA.length = maxLen := by
    simp [padA, List.length_append, List.length_replicate, Nat.add_sub_of_le ha]
  have hpadB_len : padB.length = maxLen := by
    simp [padB, List.length_append, List.length_replicate, Nat.add_sub_of_le hb]
  have hpadA_bdd : ∀ x ∈ padA, x < B := by
    intro x hx
    simp only [padA, List.mem_append, List.mem_replicate] at hx
    rcases hx with hxL | ⟨n, _, rfl⟩
    · have := hae x hxL; omega
    · omega
  have hpadB_bdd : ∀ x ∈ padB, x < B := by
    intro x hx
    simp only [padB, List.mem_append, List.mem_replicate] at hx
    rcases hx with hxL | ⟨n, _, rfl⟩
    · have := hbe x hxL; omega
    · omega
  -- Construct the List.Lex witness from profileLT a b.
  -- Case (a): a.take m < b.take m (lex on common prefix).
  -- Case (b): a.take m = b.take m and |a| > |b|.
  -- In both cases, the padded lists satisfy List.Lex (· < ·).
  -- The conversion is deferred (requires careful index arithmetic on the
  -- common prefix vs the padding boundary). The arithmetic content is
  -- fully captured by foldl_lex_mono above; what remains is the index bookkeeping.
  have hlex : List.Lex (· < ·) padA padB := by
    -- Extension helper: Lex on `take m` prefixes extends to full lists.
    have h_lex_extend : ∀ (l₁ l₂ : List ℕ) (m : ℕ),
        m ≤ l₁.length → m ≤ l₂.length →
        List.Lex (· < ·) (l₁.take m) (l₂.take m) →
        List.Lex (· < ·) l₁ l₂ := by
      intro l₁ l₂ m hm₁ hm₂ hlex
      induction m generalizing l₁ l₂ with
      | zero => simp only [List.take_zero] at hlex; cases hlex
      | succ m' ih =>
        have hl₁ : ∃ a la, l₁ = a :: la := by
          have hpos : 0 < l₁.length := by omega
          cases l₁ with
          | nil => simp at hpos
          | cons a la => exact ⟨a, la, rfl⟩
        obtain ⟨a, la, rfl⟩ := hl₁
        have hl₂ : ∃ b lb, l₂ = b :: lb := by
          have hpos : 0 < l₂.length := by omega
          cases l₂ with
          | nil => simp at hpos
          | cons b lb => exact ⟨b, lb, rfl⟩
        obtain ⟨b, lb, rfl⟩ := hl₂
        rw [show (a :: la).take (m' + 1) = a :: la.take m' from rfl,
            show (b :: lb).take (m' + 1) = b :: lb.take m' from rfl] at hlex
        cases hlex with
        | rel hlt => exact List.Lex.rel hlt
        | cons h' =>
          have hmla : m' ≤ la.length := by
            have := hm₁; simp only [List.length_cons] at this; omega
          have hmlb : m' ≤ lb.length := by
            have := hm₂; simp only [List.length_cons] at this; omega
          exact List.Lex.cons (ih la lb hmla hmlb h')
    -- Helper: `Lex (l ++ [x]) (l ++ [y])` when `x < y`.
    have h_lex_cons : ∀ (l : List ℕ) (x y : ℕ),
        x < y → List.Lex (· < ·) (l ++ [x]) (l ++ [y]) := by
      intro l x y hxy
      induction l with
      | nil => exact List.Lex.rel hxy
      | cons a l' ih => exact List.Lex.cons ih
    -- Case analysis on profileLT a b.
    unfold profileLT at hlt
    set m := min a.length b.length
    have hmA : m ≤ a.length := by omega
    have hmB : m ≤ b.length := by omega
    have hpadA_take : padA.take m = a.take m := by
      rw [hpadA, List.take_append_of_le_length hmA]
    have hpadB_take : padB.take m = b.take m := by
      rw [hpadB, List.take_append_of_le_length hmB]
    rcases hlt with hlt_a | ⟨hlt_eq, hlt_len⟩
    -- Case (a): a.take m < b.take m.
    · exact h_lex_extend padA padB m (by rw [hpadA_len]; omega) (by rw [hpadB_len]; omega)
        (by rw [hpadA_take, hpadB_take]; exact hlt_a)
    -- Case (b): a.take m = b.take m, |a| > |b|, so m = |b|.
    · -- At position |b|: padA[|b|] = a[|b|] (real, ≤ maxVal), padB[|b|] = maxVal+1 (sentinel).
      -- padA.take (|b|+1) = a.take (|b|+1) = (a.take |b|) ++ [a[|b|]] = b ++ [a[|b|]]
      -- padB.take (|b|+1) = b ++ [maxVal+1]
      -- Lex (b ++ [a[|b|]]) (b ++ [maxVal+1]) by h_lex_cons (a[|b|] < maxVal+1).
      have hm_eq : m = b.length := by omega
      have h_blen_lt_alen : b.length < a.length := by omega
      -- padA.take (b.length + 1) = a.take (b.length + 1)
      have h_padA_take : padA.take (b.length + 1) = a.take (b.length + 1) := by
        rw [hpadA, List.take_append_of_le_length (by omega)]
      -- padB.take (b.length + 1) = b ++ [maxVal+1]
      have h_padB_take : padB.take (b.length + 1) = b ++ [maxVal + 1] := by
        rw [hpadB, List.take_append, List.take_of_length_le (by omega : b.length ≤ b.length + 1),
            Nat.add_sub_cancel_left, List.take_replicate,
            Nat.min_eq_left (by omega : 1 ≤ maxLen - b.length)]
        simp only [List.replicate_one]
      -- a.take (b.length + 1) = b ++ [a.get ⟨b.length, ...⟩]
      have h_a_take : a.take (b.length + 1) = b ++ [a.get ⟨b.length, h_blen_lt_alen⟩] := by
        rw [List.take_add_one]
        rw [hm_eq] at hlt_eq
        rw [hlt_eq, List.take_of_length_le (Nat.le_refl _)]
        rw [List.getElem?_eq_getElem h_blen_lt_alen, Option.toList_some]
        rfl
      -- a[|b|] ≤ maxVal < maxVal+1.
      have h_a_lt : a.get ⟨b.length, h_blen_lt_alen⟩ < maxVal + 1 := by
        have := hae (a.get ⟨b.length, h_blen_lt_alen⟩)
          (List.get_mem a ⟨b.length, h_blen_lt_alen⟩)
        omega
      -- Apply extension with m' = |b| + 1.
      apply h_lex_extend padA padB (b.length + 1)
        (by rw [hpadA_len]; omega) (by rw [hpadB_len]; omega)
      rw [h_padA_take, h_a_take, h_padB_take]
      exact h_lex_cons b _ _ h_a_lt
  -- Apply lex-monotonicity.
  change padA.foldl (fun acc x => acc * (maxVal + 2) + x) 0 < padB.foldl
      (fun acc x => acc * (maxVal + 2) + x) 0
  rw [show (maxVal + 2) = B from rfl]
  exact foldl_lex_mono B padA padB (by rw [hpadA_len, hpadB_len]) hpadA_bdd hpadB_bdd hlex

/-- `profileRank` is bounded by `(maxVal+2)^maxLen − 1` for valid lists.

    The padded list has length `maxLen` and elements in `{0, …, maxVal + 1}`,
    which all fit in base `maxVal + 2`; its base-`(maxVal+2)` encoding is
    `< (maxVal + 2) ^ maxLen`. -/
lemma profileRank_bound (maxLen maxVal : ℕ) (L : List ℕ)
    (hlen : L.length ≤ maxLen) (helem : ∀ x ∈ L, x ≤ maxVal) :
    profileRank maxLen maxVal L < (maxVal + 2) ^ maxLen := by
  -- Generalized bound on the base-(maxVal+2) encoding.
  have h_gen : ∀ (B : ℕ) (init : ℕ) (M : List ℕ),
      0 < B → (∀ x ∈ M, x < B) →
      M.foldl (fun acc x => acc * B + x) init < (init + 1) * B ^ M.length := by
    intro B init M hB
    induction M generalizing init with
    | nil => simp [List.foldl]
    | cons a M' ih =>
      intro h
      rw [List.foldl_cons]
      have ha : a < B := h _ (List.mem_cons.mpr (Or.inl rfl))
      have hM' : ∀ x ∈ M', x < B := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
      have := ih (init * B + a) hM'
      change M'.foldl (fun acc x => acc * B + x) (init * B + a) < (init + 1) * B ^ (a :: M').length
      rw [List.length_cons, Nat.pow_succ]
      have h_coef : init * B + a + 1 ≤ (init + 1) * B := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h_mul := Nat.mul_le_mul_right (B ^ M'.length) h_coef
      rw [Nat.mul_assoc, Nat.mul_comm B (B ^ M'.length)] at h_mul
      exact lt_of_lt_of_le this h_mul
  -- Apply to the padded list.
  change (let pad := L ++ List.replicate (maxLen - L.length) (maxVal + 1)
        pad.foldl (fun acc x => acc * (maxVal + 2) + x) 0) < (maxVal + 2) ^ maxLen
  set pad := L ++ List.replicate (maxLen - L.length) (maxVal + 1)
  have hpad_len : pad.length = maxLen := by
    simp [pad, List.length_append, List.length_replicate]
    omega
  have hpad_elem : ∀ x ∈ pad, x < maxVal + 2 := by
    intro x hx
    simp only [pad, List.mem_append, List.mem_replicate] at hx
    rcases hx with hxL | ⟨n, _, rfl⟩
    · have := helem x hxL; omega
    · omega
  have := h_gen (maxVal + 2) 0 pad (by omega) hpad_elem
  rw [Nat.zero_add] at this
  rw [show pad.length = maxLen from hpad_len] at this
  simpa using this

/-- A non-increasing ℕ-valued sequence bounded below stabilizes
    (eventually constant).

    Proof: by recursion on `hi - lo` (the "room" for strict decreases).
    - If `hi ≤ lo`: `f` is squeezed to the single value `lo`.
    - Else if `f` hits `lo` at some index `j`: after `j`, the chain bound
      `f i ≤ f j = lo` plus the lower bound `lo ≤ f i` forces `f i = lo`.
    - Else (`f` stays strictly above `lo`): raise the lower bound to `lo + 1`,
      which shrinks `hi - lo` by 1 and lets us recurse.

    Implemented as a recursive proof with `termination_by hi - lo`. -/
lemma aux_anti_bounded_stabilizes (f : ℕ → ℕ) (lo hi : ℕ)
    (hanti : ∀ i, f (i + 1) ≤ f i)
    (hlo : ∀ i, lo ≤ f i)
    (hhi : ∀ i, f i ≤ hi) :
    ∃ i₀, ∀ i ≥ i₀, f (i + 1) = f i := by
  -- Helper: non-increasing ⟹ `j ≤ i ⟹ f i ≤ f j` (the chain bound).
  have h_chain : ∀ {j i : ℕ}, j ≤ i → f i ≤ f j := by
    intro j i hji
    induction hji with
    | refl => exact Nat.le_refl _
    | @step k jk ih =>
      have hk := hanti k
      exact le_trans hk ih
  -- Recursive on (hi - lo).
  if h_le : hi ≤ lo then
    have hfi : ∀ i, f i = lo := fun i => by
      have := hlo i
      have := hhi i
      omega
    exact ⟨0, fun i _ => by rw [hfi i, hfi (i + 1)]⟩
  else
    if h_hit : ∃ j, f j = lo then
      obtain ⟨j, hj⟩ := h_hit
      refine ⟨j, fun i hi_idx => ?_⟩
      have h1 : f i = lo := by
        have := hlo i
        have := h_chain hi_idx
        omega
      have h2 : f (i + 1) = lo := by
        have := hlo (i + 1)
        have := h_chain (show j ≤ i+1 by omega)
        omega
      rw [h1, h2]
    else
      push Not at h_hit
      have hlo' : ∀ i, lo + 1 ≤ f i := fun i => by
        have := hlo i
        have := h_hit i
        omega
      exact aux_anti_bounded_stabilizes f (lo + 1) hi hanti hlo' hhi
  termination_by hi - lo

/-- **Phase 3:** If `k` is the smallest value appearing infinitely often in an
    ℕ-sequence `f` (i.e., `∀ p < k, ¬ ∃ᶠ f = p`), then eventually `k ≤ f i`.

    Standard fact: `domRank < k` only finitely often → `domRank ≥ k` eventually.
    Proof: `f i < k ↔ ∃ p < k, f i = p`; commute `∃ᶠ` past the finite `∃ p < k`
    (`frequently_exists_iff` + `Set.finite_Iio`); then `not_frequently` +
    `eventually_atTop`. -/
lemma frequently_le_min_eventually_ge {f : ℕ → ℕ} {k : ℕ}
    (hmin : ∀ p < k, ¬ ∃ᶠ i in Filter.atTop, f i = p) :
    ∃ i₀, ∀ i ≥ i₀, k ≤ f i := by
  -- f i < k ↔ ∃ p ∈ Finset.range k, f i = p
  have h_lt_iff : ∀ i, f i < k ↔ ∃ p ∈ Finset.range k, f i = p := by
    intro i
    constructor
    · intro hlt; exact ⟨f i, Finset.mem_range.mpr hlt, rfl⟩
    · rintro ⟨p, hp, heq⟩; subst heq; exact Finset.mem_range.mp hp
  -- ¬ ∃ᶠ i, f i < k  (from hmin via frequently_exists_finset)
  have h_not_freq_lt : ¬ ∃ᶠ i in Filter.atTop, f i < k := by
    intro h_freq
    have h_freq' : ∃ᶠ i in Filter.atTop, ∃ p ∈ Finset.range k, f i = p :=
      h_freq.mono fun i hi => (h_lt_iff i).mp hi
    obtain ⟨p, hp, hfp⟩ := (Filter.frequently_exists_finset (Finset.range k)).mp h_freq'
    exact hmin p (Finset.mem_range.mp hp) hfp
  -- ∀ᶠ i, k ≤ f i  (from not_frequently + Nat.le_of_not_lt)
  have h_ev : ∀ᶠ i in Filter.atTop, k ≤ f i :=
    (Filter.not_frequently.mp h_not_freq_lt).mono fun _ hi => Nat.le_of_not_lt hi
  exact Filter.eventually_atTop.mp h_ev


end LeanNbadet.Determinize.Soundness
