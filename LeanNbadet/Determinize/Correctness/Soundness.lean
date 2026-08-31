import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.MacroState
import LeanNbadet.Determinize.Pipeline
import Mathlib.Data.List.TakeWhile

/-!
# Soundness: L(NBA) ⊆ L(DPA) (thesis det:1423–1537)

The soundness proof shows that every word accepted by the NBA is also accepted
by the constructed DPA. The argument tracks an accepting NBA run through the
macro-state levels and shows the DPA emits even priority infinitely often.

## Proof structure (4 steps, det:1448–1532)

1. **Profile monotonicity** (det:1454–1496): the rank-profile of the tracked
   run-state cannot get worse (increase) during a transition.
2. **Profile stabilization** (det:1498–1506): finitely many profiles → the
   k-cut eventually stabilizes at some rank k.
3. **Last rank ≥ k** (det:1508–1516): after stabilization, the last rank of
   the k-cut stays ≥ k (otherwise the accepting state would make it green).
4. **k never red** (det:1518–1532): after stabilization, rank k cannot be red
   (would force the k-cut to shrink).
5. **Conclusion**: k is green i.o., red only finitely → smallest i.o. priority
   is 2k (even) → DPA accepts.

## Key notions

- **Rank-profile** `rp(q)`: the sequence of ranks along the path from root to
  `q`'s position in the rank tree (det:1348–1355). E.g., for the rank tree
  `1→2→4`, the profile of the state at position with rank 4 is `[1, 2, 4]`.
- **k-cut** `cut_k(a)`: the prefix of profile `a` up to and including the first
   rank ≥ k (det:1397–1398). E.g., `cut_2([1,2,4]) = [1,2]`, `cut_5([1,2,4]) = [1,2,4]`.
- **Better-than** ordering `a ≺ b`: lexicographic with "longer is better on ties"
  (det:1357–1363). Corresponds to left-to-right position (lem:rp_idx).

## Plumbing guide (for thesis readers who know basic Lean)

This section maps each Lean definition/proof to its thesis counterpart,
explaining *why* the Lean proof is shaped the way it is.

### Data definitions (encoding the thesis's mathematical objects)

| Lean def        | Thesis notion           | Thesis ref     | Notes                       |
|-----------------|-------------------------|----------------|-----------------------------|
| `rankProfile`   | `rp(q)` — rank-profile  | det:1348–1355  | Walks `Component.parent`    |
| `kcut k p`      | `cut_k(a)` — k-cut      | det:1397–1398  | `takeWhile (· < k)` + first |
| `profileLT`     | `a ≺ b` — "better-than" | det:1357–1363  | lex on common prefix        |
| `profileLEk`    | `a ⪯_k b`              | det:1400–1401  | compares k-cuts             |
| `profileEqk`    | `a =_k b`              | det:1402–1403  | k-cuts equal                |
| `kcutLast`      | `mᵢ := max cᵢ`         | det:1443       | last element of k-cut       |

### Proof lemmas (the 4-step soundness argument)

**Step 2 — `profile_stabilizes`** ✅ PROVED (det:1498–1506).

*Thesis argument:* "Finitely many rank-profiles, and the sequence is
non-increasing under `⪰_k`, so it must eventually stabilize."

*Lean plumbing:* We can't say "finitely many" directly. Instead, we:
1. Encode each k-cut as a **natural number** (`profileRank`) via base-`(M+2)`
   padding + foldl. This is a *strict-order embedding*: `profileLT a b →
   rank a < rank b` (proven in `profileLT_rank`, the hardest piece).
2. Track `r i := profileRank (kcut k (profiles i))` — a non-increasing
   bounded ℕ-sequence.
3. Apply `aux_anti_bounded_stabilizes` — the standard fact that a
   non-increasing ℕ-sequence bounded below eventually stabilizes.
   Proved by recursion on `hi - lo` (the "room" for strict decreases).

*Key helper — `profileLT_rank`* ✅ PROVED. This is the lex-encoding fact:
"if `a <lex b` (in the thesis's ≺ order), then the base-B numeric encoding
of `a` is strictly smaller than that of `b`." Three sub-helpers:
  - `h_foldl_init`: base-B foldl factors out the initial accumulator
    (`L.foldl f init = init * B^|L| + L.foldl f 0`). Proved by list
    induction with `Nat.add_mul`, `Nat.mul_assoc`, `Nat.mul_comm`.
  - `h_lex_strict`: if the HEADS differ (`a₀ < b₀`), the encodings differ
    regardless of the tails (since `a₀ * B^n + enc(tail) < b₀ * B^n`).
  - `h_lex_mono`: full lex-monotonicity by `List.Lex` induction — three
    constructors `nil`/`rel`/`cons`, each handled in one case.
  - `h_lex_extend`: `List.Lex` on `take m` prefixes extends to full lists
    (by induction on `m`, using the definitional reduction of `List.take`).

**Step 1 — `profile_monotone`** ✅ PROVED (det:1454–1496). Within-component
version: position `j ≤ i` implies `profileLEk ki (rp j) (rp i)` via `rp_idx`
+ `profileLEk_of_profileLT`.

**Steps 3+4 — `step3_4_combined`** ✅ (det:1508–1532). Combined into a single
lemma because the thesis treats them as one intertwined argument. The proof
is by contradiction: assuming `position < k`, a left-child visit leads to
contradiction in two cases (right child non-empty → monotonicity violation;
right child empty → green rank `< k` → priority `< 2k` violation). The
singleton-profile structure (`[position]` after normalize_broken) means profile
stability alone cannot detect the set change in case 2 — the contradiction
requires combining profile monotonicity with priority/green reasoning.
**FULLY PROVEN** — all cases closed via `consolidated_rank_tracking`,
`green_iff_in_slice_and_ranksAtEmpty`, and `hpos_ge_k`.

### Lean tactics used (quick reference for thesis readers)

- `omega`: solves linear arithmetic over ℕ/ℤ. Cannot handle multiplication
  of two variables (e.g., `a * b`) — for that, use explicit rewriting.
- `induction ... generalizing X`: induction where `X` is universally
  quantified in the IH (so the IH can be applied to different `X` values).
- `revert ... ; induction`: move hypotheses back into the goal before
  induction, so the IH includes them.
- `rw [lemma]`: rewrite using an equation/iff. Only rewrites the FIRST
  match; use `simp only [lemma]` for all matches.
- `List.Lex (· < ·)`: Lean's built-in lexicographic order on lists.
  Three constructors: `nil` ([] < nonempty), `rel` (head strict),
  `cons` (same head, recurse on tails).
- `termination_by hi - lo`: for recursive proofs, specifies the
  well-founded measure that decreases. Lean checks this automatically.
-/

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ## Rank-profiles (det:1348–1355) -/

/-- Walk from position `i` up to the root via `parent`, collecting ranks.
    Helper for `rankProfile` (extracted to top level so lemmas can reason
    about it directly). -/
noncomputable def walkUp {poolSize : ℕ} (c : Component Q poolSize) :
    ℕ → Fin c.arity → List ℕ
  | 0, _ => []
  | fuel + 1, j =>
    c.rank j :: match c.parent j with
                | none => []
                | some p => if (j : ℕ) < (p : ℕ) then walkUp c fuel p else []
                -- guard: only recurse when parent is strictly to the right
                -- (always holds by `parent_right_of`); breaks potential cycles.

/-- `walkUp` on `fuel + 1` unfolds to `c.rank j :: match c.parent j with ...`.
    Equation lemma for the `succ` case (avoids simp recursion issues). -/
@[simp] theorem walkUp_succ {poolSize : ℕ} (c : Component Q poolSize) (fuel : ℕ) (j : Fin c.arity) :
    walkUp c (fuel + 1) j = (c.rank j : ℕ) :: match c.parent j with
                | none => ([] : List ℕ)
                | some p => if (j : ℕ) < (p : ℕ) then walkUp c fuel p else [] := by
  rfl

/-- The **rank-profile** of position `i` in a `Component`: the sequence of ranks
    along the path from the root to position `i` in the rank tree.

    Thesis (det:1348–1350): `a₁ = rank(root)`, `aₘ = rank(i)`, with each step
    being a parent-to-child edge.

    *Full implementation* walks from `i` up to the root via `parent`, collecting
    ranks, then reverses. Requires the rank-tree to be well-founded (no cycles)
    — a Phase 4 invariant. Here we use a classical specification. -/
noncomputable def rankProfile {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : List ℕ :=
  (walkUp c c.arity i).reverse

/-- The rank-profile of a state `q` (requires `q ∈ Q_t`). -/
noncomputable def rankProfileOf {poolSize : ℕ} (c : Component Q poolSize)
    (q : Q) (hq : q ∈ c.Q_t) : List ℕ :=
  match c.idxOf q with
  | some i => rankProfile c i
  | none => []  -- unreachable since q ∈ Q_t

/-! ## The k-cut (det:1397–1398) -/

/-- The **k-cut** of a rank-profile: the prefix up to and including the first
    rank ≥ k. If no rank ≥ k, returns the whole profile.

    Thesis (det:1397): `cut_k(a₁…aₙ) := a₁…aᵢ` with `i := min({n} ∪ {i | aᵢ ≥ k})`.

    Examples: `cut₂([1,2,4]) = [1,2]`, `cut₃([1,2,4]) = [1,2,4]`, `cut₁([1]) = [1]`. -/
def kcut (k : ℕ) (p : List ℕ) : List ℕ :=
  p.takeWhile (· < k) ++
    (match p.dropWhile (· < k) with
     | [] => []
     | h :: _ => [h])

/-- The last rank in the k-cut (= the rank at the cut boundary).
    Thesis (det:1443): `mᵢ := max cᵢ`. -/
def kcutLast (k : ℕ) (p : List ℕ) : ℕ :=
  (kcut k p).getLast?.getD 0

/-! ## The "better-than" ordering (det:1357–1363) -/

/-- `a ≺ b`: profile `a` is "better" (smaller position) than `b`.
    Thesis (det:1358–1360): lex order on the common prefix, with longer being
    better on ties (a strict prefix is WORSE, not better).

    By lem:rp_idx (det:1367–1372): `idx(p) < idx(q) ⟺ rp(p) ≺ rp(q)`. -/
def profileLT (a b : List ℕ) : Prop :=
  let m := min a.length b.length
  a.take m < b.take m ∨ (a.take m = b.take m ∧ a.length > b.length)

/-- `a ⪯_k b`: comparing k-cuts. `a ≤_k b` iff `cut_k(a) ≺ cut_k(b)` or
    `cut_k(a) = cut_k(b)`. -/
def profileLEk (k : ℕ) (a b : List ℕ) : Prop :=
  profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b

/-- `a =_k b`: k-cuts are equal. -/
def profileEqk (k : ℕ) (a b : List ℕ) : Prop :=
  kcut k a = kcut k b

/-- `kcut k [x] = [x]` for any `x` (singleton k-cut is always the singleton). -/
lemma kcut_singleton (k x : ℕ) : kcut k [x] = [x] := by
  simp only [kcut, List.takeWhile_cons, List.dropWhile_cons]
  by_cases hxk : decide (x < k)
  · -- x < k: takeWhile = [x], dropWhile = [] → [x] ++ [] = [x]
    simp [hxk, List.append_nil]
  · -- x ≥ k: takeWhile = [], dropWhile = [x] → [] ++ [x] = [x]
    simp [hxk, List.nil_append]

/-- `kcutLast k [x] = x` (singleton k-cut's last element is `x`). -/
lemma kcutLast_singleton (k x : ℕ) : kcutLast k [x] = x := by
  rw [kcutLast, kcut_singleton, List.getLast?_singleton, Option.getD_some]

/-- `profileLT [a] [b] ↔ a < b` (lex order on singletons is just `<`). -/
lemma profileLT_singleton {a b : ℕ} : profileLT [a] [b] ↔ a < b := by
  unfold profileLT
  simp only [List.length_singleton, Nat.min_self, List.take_cons, List.take_nil]
  constructor
  · rintro (hlt | ⟨heq, hlen⟩)
    · exact (List.lex_singleton_iff _ _).mp hlt
    · omega
  · intro hlt
    left
    exact (List.lex_singleton_iff _ _).mpr hlt

/-- `profileLEk k [a] [b] ↔ a ≤ b` (k-cut comparison on singletons is `≤`). -/
lemma profileLEk_singleton {k a b : ℕ} : profileLEk k [a] [b] ↔ a ≤ b := by
  rw [profileLEk, kcut_singleton, kcut_singleton, profileLT_singleton]
  constructor
  · rintro (hlt | heq)
    · omega
    · injection heq with heq; omega
  · intro h
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · left; exact hlt
    · right; simp [heq]

/-- `profileEqk` implies `kcutLast` equality (k-cuts are equal → last elements equal). -/
lemma kcutLast_eq_of_profileEqk {k : ℕ} {a b : List ℕ}
    (h : profileEqk k a b) : kcutLast k a = kcutLast k b := by
  rw [profileEqk] at h
  rw [kcutLast, kcutLast, h]

/-- Head of `dropWhile (· < k) p` is NOT `< k` (it's the first element not dropped). -/
private lemma head_dropWhile_not_lt {k : ℕ} {p : List ℕ} {hd : ℕ} {tl : List ℕ}
    (h : p.dropWhile (· < k) = hd :: tl) : ¬ (hd < k) := by
  induction p with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.dropWhile_cons] at h
    by_cases hp : decide (y < k) = true
    · rw [if_pos hp] at h; exact ih h
    · rw [if_neg hp] at h
      injection h with hy _
      subst hd; exact fun hlt => hp (by simp [hlt])

/-- `kcutLast k p < k` implies `kcut k p = p` (no element ≥ k was found,
    so the k-cut is the entire profile). -/
lemma kcut_eq_self_of_kcutLast_lt {k : ℕ} {p : List ℕ}
    (h : kcutLast k p < k) : kcut k p = p := by
  -- If some x ≥ k is in p, the first such x is the last element of kcut,
  -- so kcutLast ≥ k. Hence kcutLast < k ⟹ no x ≥ k ⟹ takeWhile = p ⟹ kcut = p.
  by_cases hex : ∃ x ∈ p, k ≤ x
  · obtain ⟨x, hx_mem, hx_ge⟩ := hex
    have hdrop_ne : p.dropWhile (· < k) ≠ [] := by
      intro h
      rw [List.dropWhile_eq_nil_iff] at h
      have := h x hx_mem
      rw [decide_eq_true_iff] at this
      omega
    obtain ⟨hd, tl, hdrop_eq⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hhd_ge : k ≤ hd := by
      have hnot := head_dropWhile_not_lt hdrop_eq
      omega
    -- kcut = takeWhile ++ [hd], kcutLast = hd ≥ k, contradicting h
    have hkcut : kcut k p = p.takeWhile (· < k) ++ [hd] := by
      rw [kcut, hdrop_eq]
    have hlast : kcutLast k p = hd := by
      rw [kcutLast, hkcut, List.getLast?_append]
      simp
    rw [hlast] at h
    omega
  · -- No element ≥ k: all elements < k, so takeWhile = p, dropWhile = [], kcut = p
    push_neg at hex
    have hdrop : p.dropWhile (· < k) = [] := by
      rw [List.dropWhile_eq_nil_iff]
      intro x hx; exact decide_eq_true_iff.mpr (hex x hx)
    have htw : p.takeWhile (· < k) = p := by
      rw [List.takeWhile_eq_self_iff]
      intro x hx; exact decide_eq_true_iff.mpr (hex x hx)
    rw [kcut, hdrop, List.append_nil, htw]

/-- `profileEqk k a b` + `kcutLast k a < k` implies `a = b`
    (k-cut = full profile, and k-cuts are equal). -/
lemma profile_eq_of_profileEqk_of_kcutLast_lt {k : ℕ} {a b : List ℕ}
    (h_eq : profileEqk k a b) (h_lt : kcutLast k a < k) : a = b := by
  have ha := kcut_eq_self_of_kcutLast_lt h_lt
  have hb := kcut_eq_self_of_kcutLast_lt (by rw [← kcutLast_eq_of_profileEqk h_eq]; exact h_lt)
  rw [profileEqk, ha, hb] at h_eq
  exact h_eq

/-- If `p` contains an element `≥ k`, then `kcutLast k p ≥ k`
    (the first `≥ k` element is the last element of the k-cut). -/
lemma kcutLast_ge_of_exists_ge {k : ℕ} {p : List ℕ}
    (h : ∃ x ∈ p, k ≤ x) : k ≤ kcutLast k p := by
  obtain ⟨x, hx_mem, hx_ge⟩ := h
  by_cases hdrop : p.dropWhile (· < k) = []
  · rw [List.dropWhile_eq_nil_iff] at hdrop
    have := hdrop x hx_mem
    rw [decide_eq_true_iff] at this
    omega
  · obtain ⟨hd, tl, hdrop_eq⟩ := List.exists_cons_of_ne_nil hdrop
    have hhd_ge : k ≤ hd := by
      have hnot := head_dropWhile_not_lt hdrop_eq
      omega
    have hkcut : kcut k p = p.takeWhile (· < k) ++ [hd] := by
      rw [kcut, hdrop_eq]
    have hlast : kcutLast k p = hd := by
      rw [kcutLast, hkcut, List.getLast?_append]
      simp
    rw [hlast]; exact hhd_ge

/-- **Appending a rank `≥ k` gives `profileLEk` (hmono Gap 3: left-child case).**
    If `r ≥ k`, then `profileLEk k (p ++ [r]) p`. -/
lemma profileLEk_append_ge {k r : ℕ} {p : List ℕ} (hr : k ≤ r) :
    profileLEk k (p ++ [r]) p := by
  have hrk : decide (r < k) = false := by simp; omega
  by_cases h_drop : p.dropWhile (· < k) = []
  · -- Case 1: all elements of p are < k
    --   kcut k p = p; kcut k (p ++ [r]) = p ++ [r]; profileLT (p ++ [r]) p.
    left
    have h_all := List.dropWhile_eq_nil_iff.mp h_drop
    have h_take_p : p.takeWhile (· < k) = p := List.takeWhile_eq_self_iff.mpr h_all
    have hkcut_p : kcut k p = p := by
      unfold kcut; rw [h_drop, h_take_p]; simp
    have h_take_app : (p ++ [r]).takeWhile (· < k) = p := by
      rw [List.takeWhile_append_of_pos h_all]; simp [hrk]
    have h_drop_app : (p ++ [r]).dropWhile (· < k) = [r] := by
      rw [List.dropWhile_append_of_pos h_all]; simp [hrk]
    have hkcut_app : kcut k (p ++ [r]) = p ++ [r] := by
      unfold kcut; rw [h_take_app, h_drop_app]
    rw [hkcut_app, hkcut_p]
    show profileLT (p ++ [r]) p
    unfold profileLT
    simp [List.length_append, List.take_append_of_le_length, List.take_length]
  · -- Case 2: p has element ≥ k, so kcut k (p ++ [r]) = kcut k p.
    right
    have h_p_eq : p.takeWhile (· < k) ++ p.dropWhile (· < k) = p := by simp
    have h_tw_neg : ¬ (p.takeWhile (· < k)).length = p.length := by
      intro h
      have h_sum : (p.takeWhile (· < k)).length + (p.dropWhile (· < k)).length = p.length := by
        rw [← List.length_append, h_p_eq]
      rw [h] at h_sum
      have h_dw : (p.dropWhile (· < k)).length = 0 := by omega
      exact h_drop (List.length_eq_zero_iff.mp h_dw)
    have h_take_app : (p ++ [r]).takeWhile (· < k) = p.takeWhile (· < k) := by
      rw [List.takeWhile_append, if_neg h_tw_neg]
    have h_drop_app : (p ++ [r]).dropWhile (· < k) = p.dropWhile (· < k) ++ [r] := by
      rw [List.dropWhile_append]
      cases h : p.dropWhile (· < k) with
      | nil => exact absurd h h_drop
      | cons hd tl => simp [h]
    show kcut k (p ++ [r]) = kcut k p
    unfold kcut
    rw [h_take_app, h_drop_app]
    cases h : p.dropWhile (· < k) with
    | nil => exact absurd h h_drop
    | cons hd tl => simp [h]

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
  -- (4) lex-monotonicity: `List.Lex (· < ·) padA padB → encode padA < encode padB`
  -- for same-length bounded lists. Proved by induction on `List.Lex`.
  have h_lex_mono : ∀ (padA padB : List ℕ),
      padA.length = padB.length →
      (∀ x ∈ padA, x < B) → (∀ x ∈ padB, x < B) →
      List.Lex (· < ·) padA padB →
      padA.foldl (fun acc x => acc * B + x) 0 < padB.foldl (fun acc x => acc * B + x) 0 := by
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
  -- fully captured by h_lex_mono above; what remains is the index bookkeeping.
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
  show padA.foldl (fun acc x => acc * (maxVal + 2) + x) 0 < padB.foldl (fun acc x => acc * (maxVal + 2) + x) 0
  rw [show (maxVal + 2) = B from rfl]
  exact h_lex_mono padA padB (by rw [hpadA_len, hpadB_len]) hpadA_bdd hpadB_bdd hlex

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
      show M'.foldl (fun acc x => acc * B + x) (init * B + a) < (init + 1) * B ^ (a :: M').length
      rw [List.length_cons, Nat.pow_succ]
      have h_coef : init * B + a + 1 ≤ (init + 1) * B := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h_mul := Nat.mul_le_mul_right (B ^ M'.length) h_coef
      rw [Nat.mul_assoc, Nat.mul_comm B (B ^ M'.length)] at h_mul
      exact lt_of_lt_of_le this h_mul
  -- Apply to the padded list.
  show (let pad := L ++ List.replicate (maxLen - L.length) (maxVal + 1)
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
    (hanti : ∀ i, f (i+1) ≤ f i)
    (hlo : ∀ i, lo ≤ f i)
    (hhi : ∀ i, f i ≤ hi) :
    ∃ i₀, ∀ i ≥ i₀, f (i+1) = f i := by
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
    exact ⟨0, fun i _ => by rw [hfi i, hfi (i+1)]⟩
  else
    if h_hit : ∃ j, f j = lo then
      obtain ⟨j, hj⟩ := h_hit
      refine ⟨j, fun i hi_idx => ?_⟩
      have h1 : f i = lo := by
        have := hlo i
        have := h_chain hi_idx
        omega
      have h2 : f (i+1) = lo := by
        have := hlo (i+1)
        have := h_chain (show j ≤ i+1 by omega)
        omega
      rw [h1, h2]
    else
      push_neg at h_hit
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

/-! ### Properties of `parent` and the rank tree (det:494–516) -/

/-- If `parent i = some j`, then `j > i` (parent is to the right). -/
lemma parent_right_of {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (h : c.parent i = some j) :
    (i : ℕ) < j := by
  rw [Component.parent] at h
  split at h
  · have hs := Classical.choose_spec ‹_›
    rw [Option.some_inj] at h
    rw [← h]
    exact hs.1
  · simp at h

/-- If `parent i = some j`, then `rank j < rank i` (parent has smaller rank). -/
lemma parent_rank_lt {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (h : c.parent i = some j) :
    c.rank j < c.rank i := by
  rw [Component.parent] at h
  split at h
  · have hs := Classical.choose_spec ‹_›
    rw [Option.some_inj] at h
    rw [← h]
    exact hs.2.1
  · simp at h

/-- If `parent i = some j`, then all positions `k` with `i < k < j` satisfy
    `rank i ≤ rank k` (the parent is the NEAREST position to the right with a
    strictly smaller rank). -/
lemma parent_interval {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (h : c.parent i = some j)
    {k : Fin c.arity} (hki : (i : ℕ) < k) (hkj : (k : ℕ) < j) :
    c.rank i ≤ c.rank k := by
  rw [Component.parent] at h
  split at h
  · have hs := Classical.choose_spec ‹_›
    rw [Option.some_inj] at h
    subst h
    exact hs.2.2 k hki hkj
  · simp at h

/-- The parent witness is **unique and sufficient**: if `j` satisfies the parent
    conditions (`i < j`, `rank j < rank i`, and all strictly-intermediate ranks
    are `≥ rank i`), then `parent i = some j`. Two such witnesses must be equal
    (each blocks the other), so `Classical.choose` picks this one. -/
lemma parent_eq_some {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity}
    (hij : (i : ℕ) < j) (hr : c.rank j < c.rank i)
    (hmin : ∀ k' : Fin c.arity, (i : ℕ) < k' → (k' : ℕ) < j → c.rank i ≤ c.rank k') :
    c.parent i = some j := by
  rw [Component.parent]
  have hex : ∃ m : Fin c.arity, (i : ℕ) < m ∧ c.rank m < c.rank i ∧
      ∀ k' : Fin c.arity, (i : ℕ) < k' → (k' : ℕ) < m → c.rank i ≤ c.rank k' :=
    ⟨j, hij, hr, hmin⟩
  rw [dif_pos hex]
  have huniq : ∀ (j1 j2 : Fin c.arity),
      ((i : ℕ) < j1 ∧ c.rank j1 < c.rank i ∧
        ∀ k' : Fin c.arity, (i : ℕ) < k' → (k' : ℕ) < j1 → c.rank i ≤ c.rank k') →
      ((i : ℕ) < j2 ∧ c.rank j2 < c.rank i ∧
        ∀ k' : Fin c.arity, (i : ℕ) < k' → (k' : ℕ) < j2 → c.rank i ≤ c.rank k') →
      j1 = j2 := by
    intro j1 j2 ha hb
    by_contra hne
    have hlt : (j1 : ℕ) < j2 ∨ (j2 : ℕ) < j1 := by omega
    rcases hlt with hlt | hgt
    · have := hb.2.2 j1 ha.1 hlt; omega
    · have := ha.2.2 j2 hb.1 hgt; omega
  have heq := huniq _ _ (Classical.choose_spec hex) ⟨hij, hr, hmin⟩
  rw [heq]

/-- If `parent i = none`, then no position `j > i` has `rank j < rank i`.
    Equivalently, for all `j > i`, `rank i ≤ rank j`. -/
lemma parent_none_no_smaller {poolSize : ℕ} (c : Component Q poolSize)
    {i : Fin c.arity} (h : c.parent i = none)
    {j : Fin c.arity} (hij : (i : ℕ) < j) :
    c.rank i ≤ c.rank j := by
  rw [Component.parent] at h
  split at h
  · -- Impossible: parent = some, but h says = none
    simp at h
  · -- h✝ : ¬∃ j, ... (the existential fails). h : none = none (trivially true).
    -- The useful hypothesis is the negation of the existential.
    by_contra hlt
    -- hlt : rank j < rank i (negation of ≤)
    -- h✝ : ¬∃ m, i < m ∧ rank m < rank i ∧ ...
    -- We construct a witness m satisfying the existential, contradicting h✝.
    have aux : ∀ (d : ℕ) (w : Fin c.arity), (w : ℕ) - i = d →
        (i : ℕ) < w → c.rank w < c.rank i →
        ∃ m : Fin c.arity, (i : ℕ) < m ∧ c.rank m < c.rank i ∧
        ∀ k : Fin c.arity, (i : ℕ) < k → (k : ℕ) < m → c.rank i ≤ c.rank k := by
      intro d
      refine Nat.strongRecOn d ?_
      intro d' hd' w hw_eq hiw hrw
      by_cases h3 : ∀ k : Fin c.arity, (i : ℕ) < k → (k : ℕ) < w → c.rank i ≤ c.rank k
      · exact ⟨w, hiw, hrw, h3⟩
      · push_neg at h3
        obtain ⟨k, hki, hkw, hklt⟩ := h3
        exact hd' ((k : ℕ) - i) (by omega) k (by rfl) hki hklt
    -- The existential holds for j, contradicting h✝.
    -- hlt : ¬ c.rank i ≤ c.rank j means c.rank j < c.rank i.
    have hrj : c.rank j < c.rank i := by omega
    exact absurd (aux ((j : ℕ) - i) j (by rfl) hij hrj) ‹_›

/-- If `parent i = none` and `i < j`, then `rank i < rank j` (strict).
    Follows from `parent_none_no_smaller` (≤) + `rank_injective` (= implies i=j). -/
lemma parent_strict_rank {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (hpi : c.parent i = none) (hij : (i : ℕ) < (j : ℕ)) :
    (c.rank i : ℕ) < c.rank j := by
  have hle : (c.rank i : ℕ) ≤ c.rank j := parent_none_no_smaller c hpi hij
  by_contra hcontr
  push_neg at hcontr
  have heq : (c.rank i : ℕ) = (c.rank j : ℕ) := Nat.le_antisymm hle hcontr
  have hfin_eq : c.rank i = c.rank j := Fin.eq_of_val_eq heq
  have hij' : i = j := c.rank_injective hfin_eq
  omega

/-! ## Key properties (det:1367–1372, 1454–1532) -/

/-- If `parent i = some p` and `i < k < p`, then `rank i < rank k` (strict).
    Follows from `parent_interval` (≤) + `rank_injective`. -/
lemma parent_interval_strict {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    (c.rank i : ℕ) < c.rank k := by
  have hle : c.rank i ≤ c.rank k := parent_interval c hpar hik hkp
  by_contra hcontr
  push_neg at hcontr
  have heq : (c.rank i : ℕ) = (c.rank k : ℕ) := Nat.le_antisymm hle hcontr
  have hfin_eq : c.rank i = c.rank k := Fin.eq_of_val_eq heq
  have : i = k := c.rank_injective hfin_eq
  omega

/-- Helper: `rankProfile c i` is non-empty (the walk always yields at least
    `[c.rank i]` since `c.arity ≥ 1`). -/
lemma rankProfile_nonempty {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : (rankProfile c i).length ≥ 1 := by
  show (walkUp c c.arity i).reverse.length ≥ 1
  have hpos : 0 < c.arity := c.arity_pos
  cases h : c.arity
  · omega
  · simp [walkUp, rankProfile, List.length_reverse, h]

/-- Helper: the LAST element of `rankProfile c i` is `c.rank i`.
    Since `rankProfile = walkUp.reverse`, this is `walkUp.head? = some (c.rank i)`,
    which holds because `walkUp (fuel+1) j = c.rank j :: ...`. -/
lemma rankProfile_last {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : (rankProfile c i).getLast? = some (c.rank i) := by
  show (walkUp c c.arity i).reverse.getLast? = some (c.rank i)
  rw [List.getLast?_reverse]
  have hpos : 0 < c.arity := c.arity_pos
  cases h : c.arity
  · omega
  · simp [walkUp, h]

/-- If `c.rank i ≥ k`, then `kcutLast k (rankProfile c i) ≥ k`
    (the rank is the last element of the profile, so the profile has an
    element `≥ k`). -/
lemma rankProfile_kcutLast_ge_of_rank_ge {k poolSize : ℕ} {c : Component Q poolSize}
    (i : Fin c.arity) (hri : k ≤ (c.rank i : ℕ)) :
    k ≤ kcutLast k (rankProfile c i) := by
  have hlast := rankProfile_last c i
  simp at hlast
  rw [List.getLast?_eq_some_iff] at hlast
  obtain ⟨ys, hl⟩ := hlast
  have hmem : (c.rank i : ℕ) ∈ rankProfile c i := by
    rw [hl]; simp
  exact kcutLast_ge_of_exists_ge ⟨_, hmem, hri⟩

/-- All elements of `rankProfile c i` are `< poolSize` (since each is
    `(c.rank j : ℕ)` for some `j`, and `c.rank j : Fin poolSize`).
    Used for `hbounded` in `profile_stabilizes`. -/
lemma rankProfile_elements_lt_poolSize {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : ∀ x ∈ rankProfile c i, x < poolSize := by
  intro x hx
  rw [rankProfile, List.mem_reverse] at hx
  have aux : ∀ (fuel : ℕ) (j : Fin c.arity),
      ∀ y, y ∈ walkUp c fuel j → y < poolSize := by
    intro fuel
    induction fuel with
    | zero => intro j y hy; simp [walkUp] at hy
    | succ fuel ih =>
      intro j y hy
      have h_walk : walkUp c (fuel + 1) j = (c.rank j : ℕ) ::
          (match c.parent j with
           | none => ([] : List ℕ)
           | some p => if (j : ℕ) < (p : ℕ) then walkUp c fuel p else ([] : List ℕ)) := by
        simp only [walkUp]
      rw [h_walk, List.mem_cons] at hy
      rcases hy with hy_head | hy_tail
      · subst hy_head; exact Fin.is_lt _
      · by_cases hpar : c.parent j = none
        · rw [hpar] at hy_tail; simp at hy_tail
        · obtain ⟨p, hpar⟩ := Option.ne_none_iff_exists.mp hpar
          rw [hpar.symm] at hy_tail
          have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c (hpar.symm)
          simp only [hpar.symm, if_pos hjp] at hy_tail
          exact ih p y hy_tail
  exact aux c.arity i x hx

/-- Length of `rankProfile c i` is ≤ `c.arity` (the walk has at most `arity` steps,
    since each step goes to a strictly smaller position). -/
lemma rankProfile_length_le_arity {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : (rankProfile c i).length ≤ c.arity := by
  show (walkUp c c.arity i).reverse.length ≤ c.arity
  rw [List.length_reverse]
  have aux : ∀ (fuel : ℕ) (j : Fin c.arity),
      (walkUp c fuel j).length ≤ fuel := by
    intro fuel
    induction fuel with
    | zero => intro j; simp [walkUp]
    | succ fuel ih =>
      intro j
      cases hpar : c.parent j with
      | none =>
        rw [walkUp_succ, hpar]
        simp
      | some p =>
        by_cases hjp : (j : ℕ) < (p : ℕ)
        · -- j < p: length = 1 + (walkUp c fuel p).length ≤ 1 + fuel
          have hlen : (walkUp c (fuel + 1) j).length = 1 + (walkUp c fuel p).length := by
            simp only [walkUp_succ, hpar, hjp, if_pos hjp, if_true, List.length_cons]
            omega
          rw [hlen]
          have := ih p
          omega
        · -- j ≥ p: length = 1 ≤ 1 + fuel
          have hlen : (walkUp c (fuel + 1) j).length = 1 := by
            simp only [walkUp_succ, hpar, hjp, if_neg hjp, if_false, List.length_cons,
              List.length_nil]
          rw [hlen]
          omega
  exact aux c.arity i

/-- `walkUp` produces strictly decreasing ranks (parent chain has `rank j < rank i`).
    So `rankProfile = walkUp.reverse` is strictly increasing. -/
lemma rankProfile_strictly_increasing {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : List.Pairwise (· < ·) (rankProfile c i) := by
  show List.Pairwise (· < ·) (walkUp c c.arity i).reverse
  rw [List.pairwise_reverse]
  have aux : ∀ (fuel : ℕ) (j : Fin c.arity),
      List.Pairwise (fun x y => y < x) (walkUp c fuel j) := by
    intro fuel
    induction fuel with
    | zero => intro j; simp [walkUp]
    | succ fuel ih =>
      intro j
      cases hpar : c.parent j with
      | none =>
        simp only [walkUp_succ, hpar]
        simp
      | some p =>
        simp only [walkUp_succ, hpar]
        by_cases hjp : (j : ℕ) < (p : ℕ)
        · rw [if_pos hjp]
          apply List.Pairwise.cons
          · intro y hy
            have hpar_lt : c.rank p < c.rank j := parent_rank_lt c hpar
            have h_bound : ∀ y ∈ walkUp c fuel p, y ≤ (c.rank p : ℕ) := by
              have hle : ∀ (f : ℕ) (k : Fin c.arity),
                  ∀ y, y ∈ walkUp c f k → y ≤ (c.rank k : ℕ) := by
                intro f
                induction f with
                | zero => intro k y hy; simp [walkUp] at hy
                | succ f ih =>
                  intro k y hy
                  cases hp : c.parent k with
                  | none =>
                    simp only [walkUp_succ, hp] at hy
                    have : y = (c.rank k : ℕ) := List.mem_singleton.mp hy
                    rw [this]
                  | some q =>
                    simp only [walkUp_succ, hp] at hy
                    by_cases hkq : (k : ℕ) < (q : ℕ)
                    · rw [if_pos hkq] at hy
                      cases hy with
                      | head => exact Nat.le_refl _
                      | tail _ hyt =>
                        have := ih q y hyt
                        have hpq : c.rank q < c.rank k := parent_rank_lt c hp
                        omega
                    · simp [hkq] at hy; rw [hy]
              exact hle fuel p
            have := h_bound y hy
            omega
          · exact ih p
        · rw [if_neg hjp]; simp
  exact aux c.arity i

/-- `kcut k p` of a strictly increasing list has length ≤ `k + 1`. -/
lemma kcut_length_le_of_pairwise_lt {k : ℕ} {p : List ℕ}
    (h : List.Pairwise (· < ·) p) : (kcut k p).length ≤ k + 1 := by
  have h_tw_sub : (p.takeWhile (fun x => decide (x < k))).Sublist p :=
    List.takeWhile_sublist (fun x => decide (x < k))
  have h_tw_pw : List.Pairwise (· < ·) (p.takeWhile (fun x => decide (x < k))) :=
    h.sublist h_tw_sub
  have h_tw_nodup : (p.takeWhile (fun x => decide (x < k))).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    have hpw : List.Pairwise (fun x y => x < y) (p.takeWhile (fun x => decide (x < k))) := h_tw_pw
    exact hpw.imp (fun hxy => Nat.ne_of_lt hxy)
  have h_tw_all_lt : ∀ z ∈ p.takeWhile (fun a => decide (a < k)), z < k := by
    intro z hz
    have := List.mem_takeWhile_imp hz
    exact decide_eq_true_iff.mp this
  have h_tw_le_k : (p.takeWhile (fun x => decide (x < k))).length ≤ k := by
    have h_finset_sub : (p.takeWhile (fun x => decide (x < k))).toFinset ⊆ Finset.range k := by
      intro z hz
      rw [List.mem_toFinset] at hz
      exact Finset.mem_range.mpr (h_tw_all_lt z hz)
    have h_card := Finset.card_le_card h_finset_sub
    rw [Finset.card_range] at h_card
    have h_card_eq : (p.takeWhile (fun x => decide (x < k))).toFinset.card =
        (p.takeWhile (fun x => decide (x < k))).length :=
      List.toFinset_card_of_nodup h_tw_nodup
    omega
  by_cases hdw : p.dropWhile (fun a => decide (a < k)) = []
  · unfold kcut; rw [hdw, List.append_nil]; omega
  · obtain ⟨h, tl, hdeq⟩ := List.exists_cons_of_ne_nil hdw
    unfold kcut; rw [hdeq, List.length_append]
    have : (p.takeWhile (fun a => decide (a < k))).length ≤ k := h_tw_le_k
    simp; omega

/-- All elements of `kcut k p` are in `p`. -/
lemma kcut_elements_mem {k : ℕ} {p : List ℕ} : ∀ r ∈ kcut k p, r ∈ p := by
  intro r hr
  rw [kcut] at hr
  rw [List.mem_append] at hr
  cases hr with
  | inl h_tw =>
    exact (List.takeWhile_sublist (fun a => decide (a < k))).subset h_tw
  | inr h_match =>
    cases h_drop : p.dropWhile (fun a => decide (a < k)) with
    | nil => simp only [h_drop] at h_match; simp at h_match
    | cons h tl =>
      simp only [h_drop, List.mem_singleton] at h_match
      rw [h_match]
      have : h ∈ p.dropWhile (fun a => decide (a < k)) := by rw [h_drop]; simp
      exact (List.dropWhile_sublist (fun a => decide (a < k))).subset this

-- **hmono Gap 1: normalize monotonicity (moved below, after `profileLEk_of_pointwise_le`).**
-- See `normalize_profile_le` near the end of the hmono building-blocks section.

/-- Same-length lex extension: if `Lex R a b` and `a.length = b.length`, then
    `Lex R (a ++ s₁) (b ++ s₂)` for any suffixes. The first differing element
    is within the original lists, so appending preserves the lex comparison. -/
lemma List.Lex.append_both {α : Type*} {R : α → α → Prop} {a b : List α}
    (hlex : List.Lex R a b) (hlen : a.length = b.length)
    (s₁ s₂ : List α) : List.Lex R (a ++ s₁) (b ++ s₂) := by
  induction a generalizing b s₁ s₂ with
  | nil =>
    cases b with
    | nil => cases hlex  -- Lex R [] [] is impossible (nil requires non-empty rhs)
    | cons hb tb => simp at hlen
  | cons ha ta ilt =>
    cases b with
    | nil => simp at hlen
    | cons hb tb =>
      cases hlex with
      | rel h => exact List.Lex.rel h
      | cons h =>
        apply List.Lex.cons
        have hlen' : ta.length = tb.length := by simp at hlen; omega
        exact ilt h hlen' _ _

/-- Left-extension preserves `profileLT`: if `a ≺ b`, then `(a ++ [x]) ≺ b`.
    This is the key lemma for the `rp_idx` forward direction: extending the
    profile on the leaf side (parent chain) preserves the "better-than" ordering.

    Proof: `profileLT a b` is either lex-smaller on common prefix, or same-prefix
    + longer. Both are preserved by appending to `a`:
    - Lex case: `List.Lex.append_both` extends the lex comparison to the suffix.
    - Same-prefix case: `a` was already longer; appending makes it even longer. -/
lemma profileLT_cons_left {a b : List ℕ} (x : ℕ) (h : profileLT a b) :
    profileLT (a ++ [x]) b := by
  unfold profileLT at *
  simp only [List.length_append, List.length_singleton] at *
  rcases h with hlt | ⟨heq, hlen⟩
  · -- Lex case: a.take m < b.take m where m = min(|a|,|b|).
    by_cases hcase : b.length ≤ a.length
    · -- m = b.length, m' = b.length. take doesn't change.
      have hm : min a.length b.length = b.length := by omega
      rw [hm] at hlt
      rw [show min (a.length + 1) b.length = b.length from by omega]
      left
      rw [List.take_append_of_le_length (by omega)]
      exact hlt
    · -- a.length < b.length. m = a.length, m' = a.length + 1.
      have hm : min a.length b.length = a.length := by omega
      rw [hm] at hlt
      rw [List.take_length] at hlt
      -- hlt: a < b.take a.length. Goal: (a ++ [x]).take (a.length+1) < b.take (a.length+1).
      rw [show min (a.length + 1) b.length = a.length + 1 from by omega]
      have htake_l : (a ++ [x]).take (a.length + 1) = a ++ [x] := by
        have hlen : (a ++ [x]).length = a.length + 1 := by simp [List.length_append]
        rw [← hlen, List.take_of_length_le (Nat.le_refl _)]
      have htake_r : b.take (a.length + 1) = b.take a.length ++ [b[a.length]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        rfl
      left
      rw [htake_l, htake_r]
      -- From hlt (a < b.take a.length) with |a| = |b.take a.length|, extending both
      -- by one element preserves lex.
      have hlen_eq : a.length = (b.take a.length).length := by
        rw [List.length_take]; omega
      have hlex := (List.lt_iff_lex_lt a (b.take a.length)).mp hlt
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_both hlex hlen_eq _ _)
  · -- Same-prefix + longer: a.take m = b.take m, |a| > |b|. So m = |b|, b ⊑ a.
    have hm : min a.length b.length = b.length := by omega
    rw [hm] at heq
    right
    rw [show min (a.length + 1) b.length = b.length from by omega]
    refine ⟨?_, ?_⟩
    · rw [List.take_append_of_le_length (by omega), heq]
    · omega

/-- Right-extension: `(a ++ [x])` is always better than `a` (longer is better).
    `profileLT (a ++ [x]) a` when the common prefix is all of `a`. -/
lemma profileLT_extend_self {a : List ℕ} (x : ℕ) :
    profileLT (a ++ [x]) a := by
  unfold profileLT
  simp only [List.length_append, List.length_singleton]
  right
  refine ⟨?_, ?_⟩
  · rw [show min (a.length + 1) a.length = a.length from by omega,
        List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  · omega

/-- If `x < y`, then `List.Lex (· < ·) (l ++ [x]) (l ++ [y])`: the common prefix
    `l` is traversed, then `x < y` gives the lex-decrease. -/
private lemma lex_append_last (l : List ℕ) {x y : ℕ} (h : x < y) :
    List.Lex (· < ·) (l ++ [x]) (l ++ [y]) := by
  induction l with
  | nil => exact List.Lex.rel h
  | cons hd tl ih => exact List.Lex.cons ih

lemma profileLT_append_last {a : List ℕ} {x y : ℕ} (h : x < y) :
    profileLT (a ++ [x]) (a ++ [y]) := by
  unfold profileLT
  have hlen : min (a ++ [x]).length (a ++ [y]).length = a.length + 1 := by
    simp [List.length_append]
  rw [hlen]
  left
  have hleft : (a ++ [x]).take (a.length + 1) = a ++ [x] := by
    rw [List.take_of_length_le (by simp [List.length_append])]
  have hright : (a ++ [y]).take (a.length + 1) = a ++ [y] := by
    rw [List.take_of_length_le (by simp [List.length_append])]
  rw [hleft, hright]
  exact (List.lt_iff_lex_lt _ _).mpr (lex_append_last a h)

/-- If `parent i = some p` and `i < j < p`, then `parent j = some r` with `r ≤ p`.
    
    Proof: `rank p < rank i` (parent_rank_lt) and `rank i ≤ rank j` (parent_interval),
    so `rank p < rank j`. Since `j < p` and `rank p < rank j`, there exists a
    position to the right of `j` with smaller rank, so `parent j ≠ none`.
    
    For the interval property (condition 3), we use strong induction on `p - j - 1`
    to find the nearest position satisfying all three conditions. The nearest
    such position `r ≤ p` because `p` is a candidate satisfying conditions 1-2
    (and if `r > p`, condition 3 would be violated by `p` being in `(j, r)` with
    `rank p < rank j`). -/
lemma parent_in_interval {poolSize : ℕ} (c : Component Q poolSize)
    {i p j : Fin c.arity} (hpar : c.parent i = some p) (hij : (i : ℕ) < j)
    (hjp : (j : ℕ) < (p : ℕ)) :
    ∃ r : Fin c.arity, c.parent j = some r ∧ (j : ℕ) < (r : ℕ) ∧ (r : ℕ) ≤ (p : ℕ) := by
  -- rank p < rank i (parent_rank_lt), rank i ≤ rank j (parent_interval)
  -- so rank p < rank j.
  have hrank_p_lt_i : c.rank p < c.rank i := parent_rank_lt c hpar
  have hrank_i_le_j : c.rank i ≤ c.rank j := parent_interval c hpar hij hjp
  have hrank_p_lt_j : (c.rank p : ℕ) < c.rank j := by omega
  -- A position to the right of j with smaller rank exists (p is one).
  -- Find the leftmost such via strong induction on (w - j).
  have aux : ∀ (d : ℕ) (w : Fin c.arity), (w : ℕ) - j = d →
      (j : ℕ) < w → (c.rank w : ℕ) < c.rank j →
      ∃ m : Fin c.arity, (j : ℕ) < m ∧ (c.rank m : ℕ) < c.rank j ∧
        ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < m → c.rank j ≤ c.rank k := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' w hw_eq hjw hrw
    by_cases h3 : ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < w → c.rank j ≤ c.rank k
    · exact ⟨w, hjw, hrw, h3⟩
    · push_neg at h3
      obtain ⟨k, hkj, hkw, hklt⟩ := h3
      exact hd' ((k : ℕ) - j) (by omega) k (by rfl) hkj hklt
  obtain ⟨r, hrj, hrr_lt, hr_interval⟩ :=
    aux ((p : ℕ) - j) p (by rfl) (by omega) (by omega : (c.rank p : ℕ) < c.rank j)
  -- The existential holds: r is a witness.
  have h_ex : ∃ m : Fin c.arity, (j : ℕ) < m ∧ (c.rank m : ℕ) < c.rank j ∧
      ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < m → c.rank j ≤ c.rank k :=
    ⟨r, hrj, hrr_lt, hr_interval⟩
  -- Set r' = Classical.choose h_ex
  set r' := Classical.choose h_ex
  have hr'_spec : (j : ℕ) < r' ∧ (c.rank r' : ℕ) < c.rank j ∧
      ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < r' → c.rank j ≤ c.rank k :=
    Classical.choose_spec h_ex
  -- Prove c.parent j = some r'
  have hpar_j : c.parent j = some r' := by
    rw [Component.parent]
    -- split on the if: isTrue gives goal "some (choose h✝) = some r'"
    -- isFalse gives "none = some r'" which is impossible (h_ex contradicts ¬h✝)
    split
    · rfl
    · -- isFalse branch: hneg : ¬(∃ m, ↑j < ↑m ∧ c.rank m < c.rank j ∧ ...)
      -- h_ex proves the same existential (defeq via Fin < ≡ Nat <)
      rename_i hneg
      exact absurd h_ex hneg
  refine ⟨r', hpar_j, hr'_spec.1, ?_⟩
  by_contra hcontr
  have hrp : (p : ℕ) < (r' : ℕ) := by omega
  have hle := hr'_spec.2.2 p (by omega) hrp
  omega

/-- If `parent i = some p` and `i < k < p`, then `parent k = some r` with `r ≤ p`.
    This is a consequence of `parent_in_interval` (stripped of the witness). -/
lemma parent_in_interval_simple {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    ∃ r : Fin c.arity, c.parent k = some r ∧ (r : ℕ) ≤ (p : ℕ) := by
  obtain ⟨r, hrpar, hrk, hrp⟩ := parent_in_interval c hpar hik hkp
  exact ⟨r, hrpar, hrp⟩

/-- Helper: `walkUp` with `fuel + 1` fuel decomposes as `c.rank j :: walkUp c fuel p`
    when `parent j = some p` and `j < p` (which always holds by `parent_right_of`). -/
lemma walkUp_cons {poolSize : ℕ} (c : Component Q poolSize)
    (fuel : ℕ) (j : Fin c.arity) (p : Fin c.arity)
    (hpar : c.parent j = some p) :
    walkUp c (fuel + 1) j = (c.rank j : ℕ) :: walkUp c fuel p := by
  have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c hpar
  simp only [walkUp, hpar, if_pos hjp]

/-- Helper: `walkUp` with `fuel + 1` fuel decomposes as `c.rank j :: []` when
    `parent j = none` (j is a root). -/
lemma walkUp_cons_none {poolSize : ℕ} (c : Component Q poolSize)
    (fuel : ℕ) (j : Fin c.arity)
    (hpar : c.parent j = none) :
    walkUp c (fuel + 1) j = [(c.rank j : ℕ)] := by
  simp [walkUp, hpar]

/-- Position-aware fuel-monotonicity:
    `walkUp c (c.arity + extra - (k:ℕ)) k = walkUp c (c.arity - (k:ℕ)) k`
    for all `extra`. The fuel `c.arity - (k:ℕ)` is sufficient because the parent
    chain from k visits strictly increasing positions (parent_right_of), so has
    at most `c.arity - (k:ℕ)` nodes.

    Proof by `Nat.strongRecOn` on `m = c.arity - (k+1)`. When recursing on
    parent k = some p, p > k gives `c.arity - (p+1) < c.arity - (k+1) = m`,
    so the IH (which covers all positions with smaller measure) applies. -/
lemma walkUp_extra_left {poolSize : ℕ} (c : Component Q poolSize)
    (extra : ℕ) (k : Fin c.arity) :
    walkUp c (c.arity + extra - (k : ℕ)) k = walkUp c (c.arity - (k : ℕ)) k := by
  -- We prove a universally-quantified version via Nat.strongRecOn.
  -- P(m) := ∀ (j : Fin c.arity) (e : ℕ), c.arity - ((j:ℕ)+1) = m →
  --          walkUp c (c.arity + e - j) j = walkUp c (c.arity - j) j
  -- Then for k with m = c.arity - (k+1), P(m) gives us the goal.
  have hk_lt : (k : ℕ) < c.arity := k.2
  have main : ∀ (m : ℕ) (j : Fin c.arity) (e : ℕ),
      c.arity - ((j : ℕ) + 1) = m →
      walkUp c (c.arity + e - (j : ℕ)) j = walkUp c (c.arity - (j : ℕ)) j := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' hm' j e hj_measure
    match h : c.parent j with
    | none =>
      have h1 : 1 ≤ c.arity - (j : ℕ) := by omega
      have h2 : 1 ≤ c.arity + e - (j : ℕ) := by omega
      rw [show (c.arity + e - (j : ℕ)) = (c.arity + e - (j : ℕ) - 1) + 1 from by omega,
          show (c.arity - (j : ℕ)) = (c.arity - (j : ℕ) - 1) + 1 from by omega,
          walkUp_cons_none c _ j h, walkUp_cons_none c _ j h]
    | some p =>
      have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c h
      have hp_lt : (p : ℕ) < c.arity := p.2
      have h_lhs_fuel : 1 ≤ c.arity + e - (j : ℕ) := by omega
      have h_rhs_fuel : 1 ≤ c.arity - (j : ℕ) := by omega
      rw [show (c.arity + e - (j : ℕ)) = (c.arity + e - (j : ℕ) - 1) + 1 from by omega,
          show (c.arity - (j : ℕ)) = (c.arity - (j : ℕ) - 1) + 1 from by omega,
          walkUp_cons c _ j p h, walkUp_cons c _ j p h]
      have hpm : c.arity - ((p : ℕ) + 1) < c.arity - ((j : ℕ) + 1) := by omega
      set extra_p := e + (p - (j : ℕ)) - 1
      have h_lhs_eq : c.arity + e - (j : ℕ) - 1 = c.arity + extra_p - (p : ℕ) := by
        simp only [extra_p]; omega
      have h_rhs_eq : c.arity - (j : ℕ) - 1 = c.arity + (p - (j : ℕ) - 1) - (p : ℕ) := by omega
      rw [h_lhs_eq, h_rhs_eq]
      have h_extra_p_nn : 0 ≤ extra_p := by simp only [extra_p]; omega
      have h_extra_rhs_nn : 0 ≤ p - (j : ℕ) - 1 := by omega
      have hpm' : c.arity - ((p : ℕ) + 1) < m' := by omega
      have h_lhs := hm' (c.arity - ((p : ℕ) + 1)) hpm' p extra_p (by rfl)
      have h_rhs := hm' (c.arity - ((p : ℕ) + 1)) hpm' p (p - (j : ℕ) - 1) (by rfl)
      rw [h_lhs, h_rhs]
  exact main (c.arity - ((k : ℕ) + 1)) k extra (by rfl)

/-- Helper: if `parent j = some p`, then `rankProfile c j = (rankProfile c p) ++ [c.rank j]`.

    This is the prefix-extension property: walking up via parent extends the
    profile on the leaf side. Used in the prefix-extension case of `rp_idx`.

    Proof: unfold `rankProfile = (walkUp c c.arity j).reverse`. By
    `walkUp_cons`: `walkUp c c.arity j = c.rank j :: walkUp c (c.arity-1) p`.
    After `List.reverse_cons`: `(walkUp c (c.arity-1) p).reverse ++ [c.rank j]`.
    By `walkUp_extra_left`: both `walkUp c (c.arity-1) p` and `walkUp c c.arity p`
    equal `walkUp c (c.arity - p) p`, so they're equal to each other. -/
lemma rankProfile_cons_parent {poolSize : ℕ} (c : Component Q poolSize)
    {j p : Fin c.arity} (hpar : c.parent j = some p) :
    rankProfile c j = (rankProfile c p) ++ [(c.rank j : ℕ)] := by
  have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c hpar
  have hpos : 0 < c.arity := c.arity_pos
  show (walkUp c c.arity j).reverse = (walkUp c c.arity p).reverse ++ [(c.rank j : ℕ)]
  rw [show c.arity = (c.arity - 1) + 1 from by omega,
      walkUp_cons c (c.arity - 1) j p hpar, List.reverse_cons]
  congr 1
  have hp_pos : 1 ≤ (p : ℕ) := by omega
  -- Goal: walkUp c (c.arity - 1) p = walkUp c (c.arity - 1 + 1) p
  -- (the RHS has c.arity-1+1 because we rewrote c.arity = (c.arity-1)+1 earlier)
  -- Both equal walkUp c (c.arity - p) p by walkUp_extra_left.
  have h_lhs : walkUp c (c.arity - 1) p = walkUp c (c.arity - (p : ℕ)) p := by
    conv_lhs => arg 2; rw [show c.arity - 1 = c.arity + (p - 1) - (p : ℕ) from by omega]
    exact walkUp_extra_left c (p - 1) p
  have h_rhs : walkUp c (c.arity - 1 + 1) p = walkUp c (c.arity - (p : ℕ)) p := by
    conv_lhs => arg 2; rw [show c.arity - 1 + 1 = c.arity + p - (p : ℕ) from by omega]
    exact walkUp_extra_left c p p
  rw [h_lhs, h_rhs]

/-- If `parent i = some p` and `i < k < p`, then `rankProfile c k` has
    `rankProfile c p` as a prefix: `rp k = rp p ++ suffix` with `suffix ≠ []`.
    
    Proof: strong induction on `p - k - 1`. If `parent k = r` (exists by
    `parent_in_interval`), then `rp k = rp r ++ [rank k]`. If `r = p`, done.
    If `r < p`, by IH (since `p - r - 1 < p - k - 1`), `rp r = rp p ++ suffix_r`,
    so `rp k = rp p ++ suffix_r ++ [rank k]`. -/
lemma rankProfile_prefix_of_interval {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    ∃ suffix : List ℕ, suffix ≠ [] ∧ rankProfile c k = rankProfile c p ++ suffix := by
  -- Strong induction on (p - k - 1)
  have aux : ∀ (d : ℕ) (w : Fin c.arity),
      (i : ℕ) < (w : ℕ) → (w : ℕ) < (p : ℕ) → (p : ℕ) - (w : ℕ) - 1 = d →
      ∃ suffix : List ℕ, suffix ≠ [] ∧ rankProfile c w = rankProfile c p ++ suffix := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' w hiw hwp hw_eq
    -- parent w = some r with r ≤ p (by parent_in_interval)
    obtain ⟨r, hpar_r, hwr, hrp⟩ := parent_in_interval c hpar hiw hwp
    -- rankProfile c w = rankProfile c r ++ [rank w]
    have hrp_w : rankProfile c w = rankProfile c r ++ [(c.rank w : ℕ)] :=
      rankProfile_cons_parent c hpar_r
    -- Case 1: r = p
    by_cases hrp_eq : (r : ℕ) = (p : ℕ)
    · -- r = p (Fin equality)
      have hr_eq_p : r = p := Fin.eq_of_val_eq hrp_eq
      -- suffix = [rank w]
      refine ⟨[(c.rank w : ℕ)], by simp, ?_⟩
      subst hr_eq_p
      -- Now r is replaced by p, so hrp_w: rankProfile c w = rankProfile c p ++ [rank w]
      exact hrp_w
    · -- Case 2: r < p, apply IH
      have hrp_lt : (r : ℕ) < (p : ℕ) := by omega
      have hd'' : (p : ℕ) - (r : ℕ) - 1 < d' := by omega
      obtain ⟨suffix_r, hne_r, hrp_r⟩ := hd' ((p : ℕ) - (r : ℕ) - 1) hd'' r (by omega) hrp_lt (by rfl)
      -- rankProfile c w = rankProfile c r ++ [rank w] = (rankProfile c p ++ suffix_r) ++ [rank w]
      --                  = rankProfile c p ++ (suffix_r ++ [rank w])
      refine ⟨suffix_r ++ [(c.rank w : ℕ)], ?_, ?_⟩
      · simp [hne_r]
      · rw [hrp_w, hrp_r, List.append_assoc]
  exact aux ((p : ℕ) - k - 1) k hik hkp (by rfl)

/-- If `x < y`, then `profileLT (a ++ [x]) (a ++ (y :: ys))` for any `ys`.
    The common prefix is `a`, and the first differing element is `x` vs `y` with
    `x < y`, so lex-smaller regardless of what follows. -/
lemma profileLT_prefix_diverge {a : List ℕ} {x y : ℕ} (ys : List ℕ)
    (h : x < y) : profileLT (a ++ [x]) (a ++ y :: ys) := by
  unfold profileLT
  set la := a ++ [x]
  set lb := a ++ y :: ys
  have hlen_la : la.length = a.length + 1 := by simp [la, List.length_append]
  have hlen_lb : lb.length = a.length + 1 + ys.length := by
    show (a ++ y :: ys).length = a.length + 1 + ys.length
    simp [List.length_append, List.length_cons]
    omega
  have hm : min la.length lb.length = a.length + 1 := by
    rw [hlen_la, hlen_lb]; omega
  rw [hm]
  left
  have hleft : la.take (a.length + 1) = a ++ [x] := by
    rw [← hlen_la, List.take_of_length_le (Nat.le_refl _)]
  have hright : lb.take (a.length + 1) = a ++ [y] := by
    show (a ++ y :: ys).take (a.length + 1) = a ++ [y]
    rw [show y :: ys = [y] ++ ys from rfl, ← List.append_assoc]
    have hleny : (a ++ [y]).length = a.length + 1 := by simp [List.length_append]
    conv_lhs => rw [List.take_append_of_le_length (by rw [hleny])]
    simp [hleny]
  rw [hleft, hright]
  exact (List.lt_iff_lex_lt _ _).mpr (lex_append_last a h)

/-- If `parent i = none`, then `rp i = [rank i]` (single-element profile). -/
lemma rankProfile_root {poolSize : ℕ} (c : Component Q poolSize)
    {i : Fin c.arity} (hpar : c.parent i = none) :
    rankProfile c i = [(c.rank i : ℕ)] := by
  show (walkUp c c.arity i).reverse = [(c.rank i : ℕ)]
  have hpos : 0 < c.arity := c.arity_pos
  cases h : c.arity
  · omega
  · simp [walkUp, h, hpar, List.reverse_singleton]

/-- If `parent i = none` and `i < m`, then for every element `x` of
    `rankProfile c m`, `(c.rank i : ℕ) ≤ x` (and by injectivity, `< x`).
    
    Proof: strong induction on `arity - 1 - m`. All positions on the parent chain
    from `m` to the root are > i (since parent goes right and `m > i`), so by
    `parent_none_no_smaller`, their ranks are ≥ `rank i`. -/
lemma rankProfile_elements_bound {poolSize : ℕ} (c : Component Q poolSize)
    {i m : Fin c.arity} (hpi : c.parent i = none) (him : (i : ℕ) < (m : ℕ))
    (x : ℕ) (hx : x ∈ rankProfile c m) : (c.rank i : ℕ) ≤ x := by
  rw [rankProfile, List.mem_reverse] at hx
  -- Helper: all elements of walkUp c fuel k (where k > i) are ≥ rank i
  have aux : ∀ (fuel : ℕ) (k : Fin c.arity),
      (i : ℕ) < (k : ℕ) → ∀ y, y ∈ walkUp c fuel k → (c.rank i : ℕ) ≤ y := by
    intro fuel
    induction fuel with
    | zero => intro k hk y hy; simp [walkUp] at hy
    | succ fuel ih =>
      intro k hk y hy
      -- walkUp c (fuel+1) k = c.rank k :: (match parent k with ...)
      have h_walk : walkUp c (fuel + 1) k = (c.rank k : ℕ) ::
          (match c.parent k with
           | none => ([] : List ℕ)
           | some p => if (k : ℕ) < (p : ℕ) then walkUp c fuel p else ([] : List ℕ)) := by
        simp only [walkUp]
      rw [h_walk, List.mem_cons] at hy
      cases hy with
      | inl hy_head => subst hy_head; exact parent_none_no_smaller c hpi hk
      | inr hy_tail =>
        by_cases hpar : c.parent k = none
        · rw [hpar] at hy_tail; simp at hy_tail
        · obtain ⟨p, hpar⟩ := Option.ne_none_iff_exists.mp hpar
          have hpar' : c.parent k = some p := hpar.symm
          rw [hpar'] at hy_tail
          simp at hy_tail
          have hkp : (k : ℕ) < (p : ℕ) := parent_right_of c hpar'
          first
          | (obtain ⟨_, hy_in_p⟩ := hy_tail; exact ih p (by omega) y hy_in_p)
          | exact ih p (by omega) y hy_tail
  exact aux c.arity m him x hx

/-- Strengthened: if `parent i = none` and `i < m`, then every element `x` of
    `rankProfile c m` satisfies `(c.rank i : ℕ) < x` (strict inequality).
    This follows from `rankProfile_elements_bound` + injectivity: `x ≤ rank i`
    would mean `x = rank i`, implying some position on m's parent chain has the
    same rank as i, hence by injectivity equals i, but all positions on the chain
    are > m > i. -/
lemma rankProfile_elements_strict_bound {poolSize : ℕ} (c : Component Q poolSize)
    {i m : Fin c.arity} (hpi : c.parent i = none) (him : (i : ℕ) < (m : ℕ))
    (x : ℕ) (hx : x ∈ rankProfile c m) : (c.rank i : ℕ) < x := by
  -- First get rank i ≤ x
  have hle := rankProfile_elements_bound c hpi him x hx
  -- Need strict. Suppose x = rank i, derive contradiction.
  -- Helper: all elements of walkUp c fuel k (k > i) come from positions j > i,
  -- so their ranks ≠ rank i (by injectivity), hence rank i < rank j.
  rw [rankProfile, List.mem_reverse] at hx
  have aux : ∀ (fuel : ℕ) (k : Fin c.arity),
      (i : ℕ) < (k : ℕ) → ∀ y, y ∈ walkUp c fuel k → (c.rank i : ℕ) < y := by
    intro fuel
    induction fuel with
    | zero => intro k hk y hy; simp [walkUp] at hy
    | succ fuel ih =>
      intro k hk y hy
      have h_walk : walkUp c (fuel + 1) k = (c.rank k : ℕ) ::
          (match c.parent k with
           | none => ([] : List ℕ)
           | some p => if (k : ℕ) < (p : ℕ) then walkUp c fuel p else ([] : List ℕ)) := by
        simp only [walkUp]
      rw [h_walk, List.mem_cons] at hy
      cases hy with
      | inl hy_head => subst hy_head; exact parent_strict_rank c hpi hk
      | inr hy_tail =>
        by_cases hpar : c.parent k = none
        · rw [hpar] at hy_tail; simp at hy_tail
        · obtain ⟨p, hpar⟩ := Option.ne_none_iff_exists.mp hpar
          have hpar' : c.parent k = some p := hpar.symm
          rw [hpar'] at hy_tail
          simp at hy_tail
          have hkp : (k : ℕ) < (p : ℕ) := parent_right_of c hpar'
          first
          | (obtain ⟨_, hy_in_p⟩ := hy_tail; exact ih p (by omega) y hy_in_p)
          | exact ih p (by omega) y hy_tail
  -- Contradiction: x ≤ rank i and rank i < x is fine, but if x = rank i,
  -- we need rank i < rank i which is false.
  -- Actually, use the helper directly which gives strict inequality.
  exact aux c.arity m him x hx

/-- If `parent i = some p` and `i < k < p`, then every element of the suffix
    (the part of `rankProfile c k` after the `rankProfile c p` prefix) is
    ≥ `rank i`. All positions producing these ranks are in the interval `(i, p)`,
    so `parent_interval` gives `rank i ≤ rank(pos)`.
    
    Uses `rankProfile_prefix_of_interval` for the prefix decomposition, and
    a similar induction for the bound. -/
lemma rankProfile_suffix_bound {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ))
    (x : ℕ) (hx : x ∈ (rankProfile c k).drop (rankProfile c p).length) :
    (c.rank i : ℕ) ≤ x := by
  -- Helper: for w with i < w < p, all elements of the suffix in
  -- rankProfile c w = rankProfile c p ++ suffix are ≥ rank i.
  have aux : ∀ (d : ℕ) (w : Fin c.arity),
      (i : ℕ) < (w : ℕ) → (w : ℕ) < (p : ℕ) → (p : ℕ) - (w : ℕ) - 1 = d →
      ∀ y, y ∈ (rankProfile c w).drop (rankProfile c p).length → (c.rank i : ℕ) ≤ y := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' w hiw hwp hw_eq y hy
    -- parent w = some r with r ≤ p
    obtain ⟨r, hpar_r, hwr, hrp⟩ := parent_in_interval c hpar hiw hwp
    -- rankProfile c w = rankProfile c r ++ [rank w]
    have hrp_w : rankProfile c w = rankProfile c r ++ [(c.rank w : ℕ)] :=
      rankProfile_cons_parent c hpar_r
    by_cases hrp_eq : (r : ℕ) = (p : ℕ)
    · -- r = p: suffix = drop (rankProfile c p).length (rankProfile c p ++ [rank w])
      --           = drop ... [rank w] = [rank w] (if len(rp p) ≤ 1) or something
      have hr_eq_p : r = p := Fin.eq_of_val_eq hrp_eq
      subst hr_eq_p
      -- rankProfile c w = rankProfile c p ++ [rank w]
      rw [hrp_w] at hy
      rw [List.drop_append_of_le_length (Nat.le_refl _)] at hy
      -- hy : y ∈ [rank w]
      simp at hy
      subst y
      -- rank i ≤ rank w (by parent_interval, since i < w < p)
      exact parent_interval c hpar hiw hwp
    · -- r < p: rankProfile c w = rankProfile c r ++ [rank w]
      --          and rankProfile c r = rankProfile c p ++ suffix_r
      -- So drop from rankProfile c w:
      --   drop n (rankProfile c p ++ suffix_r ++ [rank w])
      --   = drop n suffix_r ++ [rank w] (if n ≤ len(suffix_r))
      --   or [rank w] or []
      -- But we also know rankProfile c r = rankProfile c p ++ suffix_r
      have hrp_lt : (r : ℕ) < (p : ℕ) := by omega
      have hd'' : (p : ℕ) - (r : ℕ) - 1 < d' := by omega
      -- Use IH on r: for y' ∈ drop (rankProfile c p).length (rankProfile c r),
      -- rank i ≤ y'
      -- We need to decompose hy (y ∈ drop (rankProfile c p).length (rankProfile c w))
      -- After rw [hrp_w]: y ∈ drop ... (rankProfile c r ++ [rank w])
      rw [hrp_w] at hy
      -- Need (rankProfile c p).length ≤ (rankProfile c r).length
      -- (since rankProfile c r = rankProfile c p ++ suffix_r)
      have hlen_p : (rankProfile c p).length ≤ (rankProfile c r).length := by
        obtain ⟨suffix_r, hne_r, hrp_r⟩ :=
          rankProfile_prefix_of_interval c hpar (by omega : (i : ℕ) < r) hrp_lt
        rw [hrp_r]
        simp [List.length_append]
      rw [List.drop_append_of_le_length hlen_p] at hy
      -- hy : y ∈ drop n (rankProfile c r) ∨ y ∈ [rank w]
      rw [List.mem_append, List.mem_singleton] at hy
      cases hy with
      | inl hy_r => exact hd' ((p : ℕ) - (r : ℕ) - 1) hd'' r (by omega) hrp_lt (by rfl) y hy_r
      | inr hy_eq => subst hy_eq; exact parent_interval c hpar hiw hwp
  exact aux ((p : ℕ) - k - 1) k hik hkp (by rfl) x hx

/-- Strengthened: if `parent i = some p` and `i < k < p`, then every element of
    the suffix is STRICTLY > `rank i` (by `rankProfile_suffix_bound` + injectivity:
    positions producing suffix ranks are in (i, p), hence ≠ i). -/
lemma rankProfile_suffix_strict_bound {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ))
    (x : ℕ) (hx : x ∈ (rankProfile c k).drop (rankProfile c p).length) :
    (c.rank i : ℕ) < x := by
  -- Helper: for w with i < w < p, all elements of suffix are > rank i (strict)
  have aux : ∀ (d : ℕ) (w : Fin c.arity),
      (i : ℕ) < (w : ℕ) → (w : ℕ) < (p : ℕ) → (p : ℕ) - (w : ℕ) - 1 = d →
      ∀ y, y ∈ (rankProfile c w).drop (rankProfile c p).length → (c.rank i : ℕ) < y := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' w hiw hwp hw_eq y hy
    obtain ⟨r, hpar_r, hwr, hrp⟩ := parent_in_interval c hpar hiw hwp
    have hrp_w : rankProfile c w = rankProfile c r ++ [(c.rank w : ℕ)] :=
      rankProfile_cons_parent c hpar_r
    by_cases hrp_eq : (r : ℕ) = (p : ℕ)
    · have hr_eq_p : r = p := Fin.eq_of_val_eq hrp_eq
      subst hr_eq_p
      rw [hrp_w] at hy
      rw [List.drop_append_of_le_length (Nat.le_refl _)] at hy
      simp at hy
      subst y
      -- rank i < rank w: by parent_interval (rank i ≤ rank w) + rank_injective
      have hle : c.rank i ≤ c.rank w := parent_interval c hpar hiw hwp
      -- If rank i = rank w, then i = w, but i < w, contradiction
      by_contra hcontr
      push_neg at hcontr
      have heq : (c.rank i : ℕ) = (c.rank w : ℕ) := Nat.le_antisymm hle hcontr
      have hfin_eq : c.rank i = c.rank w := Fin.eq_of_val_eq heq
      have : i = w := c.rank_injective hfin_eq
      omega
    · have hrp_lt : (r : ℕ) < (p : ℕ) := by omega
      have hd'' : (p : ℕ) - (r : ℕ) - 1 < d' := by omega
      have hlen_p : (rankProfile c p).length ≤ (rankProfile c r).length := by
        obtain ⟨suffix_r, hne_r, hrp_r⟩ :=
          rankProfile_prefix_of_interval c hpar (by omega : (i : ℕ) < r) hrp_lt
        rw [hrp_r]
        simp [List.length_append]
      rw [hrp_w, List.drop_append_of_le_length hlen_p] at hy
      rw [List.mem_append, List.mem_singleton] at hy
      cases hy with
      | inl hy_r => exact hd' ((p : ℕ) - (r : ℕ) - 1) hd'' r (by omega) hrp_lt (by rfl) y hy_r
      | inr hy_eq =>
        subst hy_eq
        have hle : c.rank i ≤ c.rank w := parent_interval c hpar hiw hwp
        by_contra hcontr
        push_neg at hcontr
        have heq : (c.rank i : ℕ) = (c.rank w : ℕ) := Nat.le_antisymm hle hcontr
        have hfin_eq : c.rank i = c.rank w := Fin.eq_of_val_eq heq
        have : i = w := c.rank_injective hfin_eq
        omega
  exact aux ((p : ℕ) - k - 1) k hik hkp (by rfl) x hx

/-- Helper: if `profileLT a b`, then `profileLT (a ++ suffix) b` for any suffix.
    Appending to the smaller (better) profile preserves profileLT. -/
lemma profileLT_append_left {a b suffix : List ℕ} (h : profileLT a b) :
    profileLT (a ++ suffix) b := by
  rcases Nat.le_total a.length b.length with hle | hle
  · -- a.length ≤ b.length: profileLT a b must be lex-less (right disjunct impossible)
    unfold profileLT at h
    rw [min_eq_left hle] at h
    rcases h with hlex | ⟨heq, hgtr⟩
    · -- hlex: a.take a.length < b.take a.length
      have hlex_lex : List.Lex (fun x y => x < y) (a.take a.length) (b.take a.length) :=
        (List.lt_iff_lex_lt _ _).mp hlex
      have hlen : (a.take a.length).length = (b.take a.length).length := by
        simp [List.length_take, min_eq_left hle]
      have ha_take : a.take a.length = a := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
      have hm_new_le : a.length ≤ min (a ++ suffix).length b.length := by
        rw [List.length_append]
        exact Nat.le_min.mpr ⟨Nat.le_add_right _ _, hle⟩
      unfold profileLT
      have htake_as :
          (a ++ suffix).take (min (a ++ suffix).length b.length) =
          a.take a.length ++ suffix.take (min (a ++ suffix).length b.length - a.length) := by
        rw [List.take_append]
        have h1 : a.take (min (a ++ suffix).length b.length) = a.take a.length := by
          have := (List.take_eq_self_iff _).mpr hm_new_le
          rw [this]; exact ha_take.symm
        rw [h1]
      have htake_b :
          b.take (min (a ++ suffix).length b.length) =
          b.take a.length ++ (b.drop a.length).take (min (a ++ suffix).length b.length - a.length) := by
        have h1 : (b.take a.length).length = a.length := by
          simp [List.length_take, min_eq_left hle]
        have h2 : (b.take a.length).take (min (a ++ suffix).length b.length) = b.take a.length :=
          (List.take_eq_self_iff _).mpr (by rw [h1]; exact hm_new_le)
        have step1 :
            b.take (min (a ++ suffix).length b.length) =
            (b.take a.length ++ b.drop a.length).take (min (a ++ suffix).length b.length) :=
          congrArg (fun x => x.take (min (a ++ suffix).length b.length))
            (List.take_append_drop a.length b).symm
        rw [step1, List.take_append, h1, h2]
      -- Use change to expand profileLT's let-binding
      change (a ++ suffix).take (min (a ++ suffix).length b.length) <
        b.take (min (a ++ suffix).length b.length) ∨ _
      rw [htake_as, htake_b]
      left
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_both hlex_lex hlen _ _)
    · exfalso; omega
  · -- a.length > b.length: m_new = m_old = b.length, comparison exactly preserved
    have hm_old : min a.length b.length = b.length := min_eq_right hle
    have hm_new : min (a ++ suffix).length b.length = b.length :=
      min_eq_right (by simp only [List.length_append]; omega)
    have htake : (a ++ suffix).take b.length = a.take b.length := by
      rw [List.take_append_of_le_length hle]
    unfold profileLT at h
    rw [hm_old] at h
    unfold profileLT
    rw [hm_new]
    show (a ++ suffix).take b.length < b.take b.length ∨ _
    rw [htake]
    rcases h with hlex | ⟨heq, hgtr⟩
    · exact Or.inl hlex
    · exact Or.inr ⟨heq, by simp only [List.length_append]; omega⟩

/-- profileLT is irreflexive. -/
lemma profileLT_irrefl (a : List ℕ) : ¬profileLT a a := by
  intro h
  unfold profileLT at h
  rcases h with hlex | ⟨heq, hgtr⟩
  · -- hlex: take m a < take m a → contradiction
    have inst : Std.Asymm (fun (x y : List ℕ) => x < y) := inferInstance
    exact inst.asymm _ _ hlex hlex
  · exact Nat.lt_irrefl _ hgtr

/-- profileLT is asymmetric. -/
lemma profileLT_asymm {a b : List ℕ} (h : profileLT a b) : ¬profileLT b a := by
  intro h2
  unfold profileLT at h h2
  have hm : min b.length a.length = min a.length b.length := by omega
  rw [hm] at h2
  have inst : Std.Asymm (fun (x y : List ℕ) => x < y) := inferInstance
  rcases h with hlex1 | ⟨heq1, hgtr1⟩
  · rcases h2 with hlex2 | ⟨heq2, hgtr2⟩
    · -- take m a < take m b and take m b < take m a → contradiction
      exact inst.asymm _ _ hlex1 hlex2
    · -- hlex1: take m a < take m b, heq2: take m b = take m a → take m a < take m a
      rw [← heq2] at hlex1
      exact inst.asymm _ _ hlex1 hlex1
  · rcases h2 with hlex2 | ⟨heq2, hgtr2⟩
    · -- heq1: take m a = take m b, hlex2: take m b < take m a → take m a < take m a
      rw [heq1] at hlex2
      exact inst.asymm _ _ hlex2 hlex2
    · -- Both prefix-extension: a.length > b.length and b.length > a.length
      omega

/-- `profileLT` is transitive. Via the `profileRank` strict-order embedding and
    trichotomy of `<` on lists. -/
lemma profileLT_trans {a b c : List ℕ} (hab : profileLT a b) (hbc : profileLT b c) :
    profileLT a c := by
  have h_elem_bound : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.max?.getD 0 := by
    intro l x hx
    cases h : l.max? with
    | none => simp [List.max?_eq_none_iff.mp h] at hx
    | some m =>
      have hm := (List.max?_eq_some_iff.mp h)
      simp [h]; exact hm.2 x hx
  set maxLen := max (max a.length b.length) c.length
  set maxVal := max (max (a.max?.getD 0) (b.max?.getD 0)) (c.max?.getD 0)
  have ha_len : a.length ≤ maxLen := by simp [maxLen]
  have hb_len : b.length ≤ maxLen := by simp [maxLen]
  have hc_len : c.length ≤ maxLen := by simp [maxLen]
  have hae : ∀ x ∈ a, x ≤ maxVal := fun x hx =>
    Nat.le_trans (h_elem_bound a x hx) (by simp [maxVal])
  have hbe : ∀ x ∈ b, x ≤ maxVal := fun x hx =>
    Nat.le_trans (h_elem_bound b x hx) (by simp [maxVal])
  have hce : ∀ x ∈ c, x ≤ maxVal := fun x hx =>
    Nat.le_trans (h_elem_bound c x hx) (by simp [maxVal])
  have hra_lt_b := profileLT_rank maxLen maxVal hab ha_len hb_len hae hbe
  have hrb_lt_c := profileLT_rank maxLen maxVal hbc hb_len hc_len hbe hce
  have hra_lt_c : profileRank maxLen maxVal a < profileRank maxLen maxVal c :=
    Nat.lt_trans hra_lt_b hrb_lt_c
  by_contra h_neg
  by_cases hac : profileLT a c
  · exact h_neg hac
  · by_cases hca : profileLT c a
    · have hrc_lt_a := profileLT_rank maxLen maxVal hca hc_len ha_len hce hae
      exact Nat.lt_irrefl _ (Nat.lt_trans hra_lt_c hrc_lt_a)
    · simp only [profileLT] at hac hca
      have hm : min c.length a.length = min a.length c.length := by omega
      rw [hm] at hca
      have hn_lt_ac : ¬(a.take (min a.length c.length) < c.take (min a.length c.length)) :=
        fun h => hac (Or.inl h)
      have hn_ext_ac : a.take (min a.length c.length) = c.take (min a.length c.length) → ¬(a.length > c.length) :=
        fun heq h => hac (Or.inr ⟨heq, h⟩)
      have hn_lt_ca : ¬(c.take (min a.length c.length) < a.take (min a.length c.length)) :=
        fun h => hca (Or.inl h)
      have hn_ext_ca : c.take (min a.length c.length) = a.take (min a.length c.length) → ¬(c.length > a.length) :=
        fun heq h => hca (Or.inr ⟨heq, h⟩)
      rcases lt_trichotomy (a.take (min a.length c.length)) (c.take (min a.length c.length)) with hlt | heq | hgt
      · exact hn_lt_ac hlt
      · have h_not_gt : ¬(a.length > c.length) := hn_ext_ac heq
        have h_not_gt2 : ¬(c.length > a.length) := hn_ext_ca heq.symm
        have hlen_eq : a.length = c.length := by omega
        have ha_take : a.take (min a.length c.length) = a := by
          have hm : min a.length c.length = a.length := by rw [hlen_eq]; omega
          rw [hm]; exact (List.take_eq_self_iff _).mpr (Nat.le_refl _)
        have hc_take : c.take (min a.length c.length) = c := by
          have hm : min a.length c.length = c.length := by rw [hlen_eq]; omega
          rw [hm]; exact (List.take_eq_self_iff _).mpr (Nat.le_refl _)
        rw [ha_take, hc_take] at heq
        subst heq
        exact profileLT_asymm hab hbc
      · exact hn_lt_ca hgt

/-- `profileLEk` is transitive: `a ⪯_k b` and `b ⪯_k c` imply `a ⪯_k c`.
    Four cases from the two disjunctions (profileLT or kcut-equal), using
    `profileLT_trans` for the (LT, LT) case and `eq_trans` for (eq, eq). -/
lemma profileLEk_trans (k : ℕ) {a b c : List ℕ}
    (hab : profileLEk k a b) (hbc : profileLEk k b c) :
    profileLEk k a c := by
  unfold profileLEk at hab hbc ⊢
  rcases hab with hlt_ab | heq_ab
  · rcases hbc with hlt_bc | heq_bc
    · exact Or.inl (profileLT_trans hlt_ab hlt_bc)
    · rw [heq_bc] at hlt_ab; exact Or.inl hlt_ab
  · rcases hbc with hlt_bc | heq_bc
    · rw [← heq_ab] at hlt_bc; exact Or.inl hlt_bc
    · exact Or.inr (heq_ab.trans heq_bc)

/-- `profileLEk` is reflexive: `a ⪯_k a`. Trivially `kcut k a = kcut k a`. -/
lemma profileLEk_refl (k : ℕ) (a : List ℕ) : profileLEk k a a := by
  unfold profileLEk; exact Or.inr rfl

/-- `profileEqk` is reflexive. -/
lemma profileEqk_refl (k : ℕ) (a : List ℕ) : profileEqk k a a := rfl

/-- If `parent i = some p`, then `rankProfile c p` is a prefix of `rankProfile c k`
    for any `k` with `i < k < p` (the walk-up from `k` passes through `p`).

    Proof: strong induction on `p - k - 1`. `parent k = some t` with `k < t ≤ p`
    (because `rank p < rank i ≤ rank k`, so `p` is a candidate for parent of `k`,
    and parent is the nearest, so `t ≤ p`). If `t = p`: `rp k = rp p ++ [rank k]`.
    If `t < p`: by IH, `rp t = rp p ++ middle'`, so `rp k = rp t ++ [rank k] =
    rp p ++ middle' ++ [rank k]`. -/
lemma rankProfile_extends {poolSize : ℕ} (c : Component Q poolSize)
    {i p : Fin c.arity} (hpar : c.parent i = some p)
    {k : Fin c.arity} (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    ∃ middle : List ℕ, rankProfile c k = rankProfile c p ++ middle ∧
      ∀ x ∈ middle, (c.rank i : ℕ) < x := by
  have hrank_p_lt_i : c.rank p < c.rank i := parent_rank_lt c hpar
  have hrank_i_le_k : c.rank i ≤ c.rank k := parent_interval c hpar hik hkp
  have hrank_p_lt_k : (c.rank p : ℕ) < (c.rank k : ℕ) := by omega
  have aux : ∀ (d : ℕ) (k : Fin c.arity),
      (i : ℕ) < (k : ℕ) → (k : ℕ) < (p : ℕ) → (p : ℕ) - (k : ℕ) - 1 = d →
      ∃ middle : List ℕ, rankProfile c k = rankProfile c p ++ middle ∧
        ∀ x ∈ middle, (c.rank i : ℕ) < x := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' k hik hkp hdeq
    have hrank_i_le_k : c.rank i ≤ c.rank k := parent_interval c hpar hik hkp
    have hrank_p_lt_k : (c.rank p : ℕ) < (c.rank k : ℕ) := by omega
    by_cases hpar_k : c.parent k = none
    · have : (c.rank k : ℕ) ≤ (c.rank p : ℕ) := parent_none_no_smaller c hpar_k (by omega)
      omega
    · obtain ⟨t, hpar_t⟩ := Option.ne_none_iff_exists.mp hpar_k
      have hpar_t : c.parent k = some t := hpar_t.symm
      have hkt : (k : ℕ) < (t : ℕ) := parent_right_of c hpar_t
      have ht_le_p : (t : ℕ) ≤ (p : ℕ) := by
        by_contra hgt
        have hp_lt_t : (p : ℕ) < t := by omega
        have hle := parent_interval c hpar_t (by omega) hp_lt_t
        omega
      have hrp_k : rankProfile c k = rankProfile c t ++ [(c.rank k : ℕ)] :=
        rankProfile_cons_parent c hpar_t
      -- rank i < rank k: from parent_interval (rank i ≤ rank k) + rank_injective (k ≠ i)
      have hrank_i_lt_k : (c.rank i : ℕ) < (c.rank k : ℕ) := by
        have hne : k ≠ i := by omega
        have hne_rank : c.rank k ≠ c.rank i := fun h => hne (c.rank_injective h)
        have hle : c.rank i ≤ c.rank k := parent_interval c hpar hik hkp
        omega
      by_cases hteq : (t : ℕ) = (p : ℕ)
      · have : t = p := Fin.eq_of_val_eq hteq
        subst this
        refine ⟨[(c.rank k : ℕ)], ⟨?_, ?_⟩⟩
        · rw [hrp_k]
        · intro x hx
          rw [List.mem_cons] at hx
          cases hx with
          | inl h => rw [h]; exact hrank_i_lt_k
          | inr h => simp at h
      · have htp : (t : ℕ) < (p : ℕ) := by omega
        have hd'' : (p : ℕ) - (t : ℕ) - 1 < d' := by omega
        have hih := hd' ((p : ℕ) - (t : ℕ) - 1) hd'' t (by omega) htp (by rfl)
        obtain ⟨middle', hih_eq, hih_lt⟩ := hih
        refine ⟨middle' ++ [(c.rank k : ℕ)], ⟨?_, ?_⟩⟩
        · rw [hrp_k, hih_eq, List.append_assoc]
        · intro x hx
          rw [List.mem_append, List.mem_cons] at hx
          cases hx with
          | inl hx_mid => exact hih_lt x hx_mid
          | inr h => cases h with
            | inl heq => rw [heq]; exact hrank_i_lt_k
            | inr h => simp at h
  obtain ⟨middle, h_eq, h_lt⟩ := aux ((p : ℕ) - (k : ℕ) - 1) k hik hkp (by rfl)
  exact ⟨middle, h_eq, h_lt⟩

/-- lem:rp_idx: the "better-than" ordering on rank-profiles corresponds to the
    left-to-right position order in the tuple. -/
lemma rp_idx {poolSize : ℕ} (c : Component Q poolSize)
    {p q : Fin c.arity} :
    (p : ℕ) < q ↔ profileLT (rankProfile c p) (rankProfile c q) := by
  -- Forward direction (shared by both directions)
  have aux : ∀ (d : ℕ) (a b : Fin c.arity),
      (a : ℕ) < (b : ℕ) → (b : ℕ) - (a : ℕ) - 1 = d →
      profileLT (rankProfile c a) (rankProfile c b) := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' a b hab hdeq
    by_cases hpar : c.parent a = none
    · -- Case 1: a is root. rp a = [rank a].
      have hrp_a : rankProfile c a = [(c.rank a : ℕ)] := rankProfile_root c hpar
      -- All elements of rp b are > rank a
      have hbound : ∀ x, x ∈ rankProfile c b → (c.rank a : ℕ) < x :=
        rankProfile_elements_strict_bound c hpar hab
      -- rp b is nonempty → first element exists and > rank a
      have hne : (rankProfile c b).length ≥ 1 := rankProfile_nonempty c b
      -- Use profileLT_prefix_diverge with a = [] (empty common prefix)
      rw [hrp_a]
      -- rp b is nonempty → first element exists and > rank a
      cases hrp_b : rankProfile c b with
      | nil =>
        rw [List.eq_nil_iff_length_eq_zero] at hrp_b
        omega
      | cons first_elem rest =>
        -- hrp_b : rankProfile c b = first_elem :: rest
        -- profileLT [rank a] (first_elem :: rest) where rank a < first_elem
        have hmem : first_elem ∈ rankProfile c b := by
          rw [hrp_b]; simp [List.mem_cons]
        have hlt : (c.rank a : ℕ) < first_elem := hbound first_elem hmem
        -- Goal: profileLT [rank a] (first_elem :: rest), use prefix_diverge
        exact @profileLT_prefix_diverge [] _ _ rest hlt
    · -- Case 2: parent a = some r
      obtain ⟨r, hpar_r⟩ := Option.ne_none_iff_exists.mp hpar
      have hpar_r : c.parent a = some r := hpar_r.symm
      have har : (a : ℕ) < (r : ℕ) := parent_right_of c hpar_r
      have hrp_a : rankProfile c a = rankProfile c r ++ [(c.rank a : ℕ)] :=
        rankProfile_cons_parent c hpar_r
      by_cases hr_eq_q : (r : ℕ) = (b : ℕ)
      · -- r = q: rp a = rp q ++ [rank a], longer → profileLT
        have hr_fin_eq : r = b := Fin.eq_of_val_eq hr_eq_q
        -- Replace r with b in hrp_a
        rw [hr_fin_eq] at hrp_a
        rw [hrp_a]
        -- profileLT (rp b ++ [rank a]) (rp b): right disjunct (longer)
        have hlen_a : (rankProfile c b ++ [(c.rank a : ℕ)]).length =
            (rankProfile c b).length + 1 := by simp [List.length_append]
        have hm : min (rankProfile c b ++ [(c.rank a : ℕ)]).length (rankProfile c b).length
            = (rankProfile c b).length := by rw [hlen_a]; omega
        have htake_left : (rankProfile c b ++ [(c.rank a : ℕ)]).take (rankProfile c b).length
            = rankProfile c b := by
          rw [List.take_append_of_le_length (Nat.le_refl _),
              (List.take_eq_self_iff _).mpr (Nat.le_refl _)]
        have htake_right : (rankProfile c b).take (rankProfile c b).length = rankProfile c b :=
          (List.take_eq_self_iff _).mpr (Nat.le_refl _)
        -- Right disjunct of profileLT
        right
        show (rankProfile c b ++ [(c.rank a : ℕ)]).take
            (min (rankProfile c b ++ [(c.rank a : ℕ)]).length (rankProfile c b).length) =
            (rankProfile c b).take
            (min (rankProfile c b ++ [(c.rank a : ℕ)]).length (rankProfile c b).length)
            ∧ (rankProfile c b ++ [(c.rank a : ℕ)]).length > (rankProfile c b).length
        rw [hm, htake_left, htake_right]
        refine ⟨rfl, by omega⟩
      · -- r ≠ q. Either r < q or r > q.
        have hr_ne_b : (r : ℕ) ≠ (b : ℕ) := hr_eq_q
        by_cases hrb : (r : ℕ) < (b : ℕ)
        · -- r < q: by IH on (r, q), profileLT (rp r) (rp q)
          have hd'' : (b : ℕ) - (r : ℕ) - 1 < d' := by omega
          have hih := hd' ((b : ℕ) - (r : ℕ) - 1) hd'' r b hrb (by rfl)
          -- rp a = rp r ++ [rank a], and profileLT (rp r) (rp q)
          -- Need: profileLT (rp r ++ [rank a]) (rp q)
          rw [hrp_a]
          exact profileLT_append_left hih
        · -- r > q: p < q < r. parent_interval gives parent q = some s with s ≤ r.
          have hqr : (b : ℕ) < (r : ℕ) := by omega
          obtain ⟨s, hpar_s, hqs, hsr⟩ := parent_in_interval c hpar_r hab hqr
          -- rp q = rp s ++ [rank q], rp a (=rp p) = rp r ++ [rank p]
          have hrp_b : rankProfile c b = rankProfile c s ++ [(c.rank b : ℕ)] :=
            rankProfile_cons_parent c hpar_s
          -- Compare s and r:
          by_cases hsr_eq : (s : ℕ) = (r : ℕ)
          · -- s = r: rp p = rp r ++ [rank p], rp q = rp r ++ [rank q]
            -- rank p < rank q (by parent_interval_strict, since p < q < r)
            have hrank_lt : (c.rank a : ℕ) < (c.rank b : ℕ) :=
              parent_interval_strict c hpar_r hab hqr
            rw [hrp_a, hrp_b]
            have hs_fin : s = r := Fin.eq_of_val_eq hsr_eq
            rw [hs_fin]
            exact profileLT_append_last hrank_lt
          · -- s < r: rp s extends rp r (walk-up from s passes through r)
            have h_extends : ∃ middle : List ℕ,
                rankProfile c s = rankProfile c r ++ middle ∧
                ∀ x ∈ middle, (c.rank a : ℕ) < x := by
              exact rankProfile_extends c hpar_r (by omega : (a:ℕ) < s) (by omega : (s:ℕ) < (r:ℕ))
            obtain ⟨middle, hrp_s_extends, hmiddle_gt⟩ := h_extends
            have hrank_lt : (c.rank a : ℕ) < (c.rank b : ℕ) :=
              parent_interval_strict c hpar_r hab hqr
            rw [hrp_a, hrp_b, hrp_s_extends]
            by_cases h_middle : middle = []
            · rw [h_middle, List.append_nil]
              exact profileLT_append_last hrank_lt
            · obtain ⟨c1, rest, h_middle_decomp⟩ :
                ∃ c1 rest, middle = c1 :: rest := by
                cases middle with
                | nil => exact absurd rfl h_middle
                | cons hd tl => exact ⟨hd, tl, rfl⟩
              have hc1_gt : (c.rank a : ℕ) < c1 := by
                rw [h_middle_decomp] at hmiddle_gt
                exact hmiddle_gt c1 (by simp)
              rw [h_middle_decomp, List.append_assoc]
              exact @profileLT_prefix_diverge (rankProfile c r) _ _ (rest ++ [(c.rank b : ℕ)])
                hc1_gt
  constructor
  · -- Forward: p < q → profileLT (rp p) (rp q)
    intro hpq
    exact aux ((q : ℕ) - (p : ℕ) - 1) p q hpq (by rfl)
  · -- Backward: profileLT (rp p) (rp q) → p < q
    intro hprof
    by_contra hnpq
    push_neg at hnpq
    -- hnpq : q ≤ p
    by_cases hp_eq : (p : ℕ) = (q : ℕ)
    · -- p = q: profileLT (rp p) (rp p) contradicts irreflexivity
      have : p = q := Fin.eq_of_val_eq hp_eq
      subst this
      exact profileLT_irrefl _ hprof
    · -- p ≠ q, so q < p (from hnpq)
      have hqp : (q : ℕ) < (p : ℕ) := by omega
      -- Forward direction: q < p → profileLT (rp q) (rp p)
      have hrev := aux ((p : ℕ) - (q : ℕ) - 1) q p hqp (by rfl)
      -- profileLT (rp q) (rp p) and profileLT (rp p) (rp q) → contradiction
      exact profileLT_asymm hrev hprof

/-- Helper: if all elements of `l` satisfy `p`, then `takeWhile p l = l`. -/
private lemma takeWhile_all_eq (p : ℕ → Bool) (l : List ℕ)
    (h : ∀ e ∈ l, p e = true) : l.takeWhile p = l := by
  exact List.takeWhile_eq_self_iff.mpr h

/-- Helper: if all elements of `l` satisfy `p`, then `dropWhile p l = []`. -/
private lemma dropWhile_all_eq (p : ℕ → Bool) (l : List ℕ)
    (h : ∀ e ∈ l, p e = true) : l.dropWhile p = [] := by
  exact List.dropWhile_eq_nil_iff.mpr h

/-- Helper: `l.isEmpty = true ↔ l = []`. -/
private lemma isEmpty_true_iff_eq_nil (l : List ℕ) : l.isEmpty = true ↔ l = ([] : List ℕ) := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons hd tl => simp [List.isEmpty] at h
  · intro h; rw [h]; rfl

/-- Helper: `l.isEmpty = false ↔ l ≠ []`. -/
private lemma isEmpty_false_iff_ne_nil (l : List ℕ) : l.isEmpty = false ↔ l ≠ ([] : List ℕ) := by
  constructor
  · intro h hempty
    rw [hempty] at h
    simp [List.isEmpty] at h
  · intro h
    cases l with
    | nil => exact absurd rfl h
    | cons hd tl => simp [List.isEmpty]

/-- Helper: convert `x = false` to `¬ (x = true)` for Bool. -/
private lemma bool_false_imp_ne_true {x : Bool} (h : x = false) : ¬ (x = true) := by
  intro h2
  rw [h] at h2
  exact absurd h2 (by decide)

/-- Predicate used by `kcut`: `decide (x < k)`. -/
private def kp (k : ℕ) (x : ℕ) : Bool := decide (x < k)

/-- Helper: `kcut k p = p` if every element of `p` is `< k`. -/
private lemma kcut_eq_self_of_all_lt (k : ℕ) (p : List ℕ)
    (h : ∀ e ∈ p, e < k) : kcut k p = p := by
  -- kcut k p = p.takeWhile (kp k) ++ (match p.dropWhile (kp k) with [] => [] | h::_ => [h])
  have h_all : ∀ e ∈ p, kp k e = true := fun e he => by simp [kp, h e he]
  show p.takeWhile (kp k) ++
      (match p.dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]) = p
  rw [takeWhile_all_eq _ _ h_all, dropWhile_all_eq _ _ h_all]
  rw [List.append_nil]

/-- Helper: if `b` has an element `≥ k`, then `kcut k (b ++ suffix) = kcut k b`.
    Boundary is inside `b`, so the suffix has no effect. -/
private lemma kcut_append_eq_of_boundary (k : ℕ) (b suffix : List ℕ)
    (hb : ∃ e ∈ b, k ≤ e) : kcut k (b ++ suffix) = kcut k b := by
  obtain ⟨e, he, hek⟩ := hb
  have hne : kp k e = false := by simp [kp, hek]
  -- takeWhile p b ≠ b: takeWhile p b has length < b.length
  have h_tw_b_len : ¬ (b.takeWhile (kp k)).length = b.length := by
    intro hlen
    have hpfx : (b.takeWhile (kp k)) <+: b := @List.takeWhile_prefix ℕ b (kp k)
    rcases hpfx with ⟨t, ht⟩
    have h_tlen : (b.takeWhile (kp k)).length + t.length = b.length := by
      have := congrArg List.length ht
      simpa [List.length_append] using this
    have ht_len : t.length = 0 := by omega
    have ht_empty : t = ([] : List ℕ) := by cases t with | nil => rfl | cons _ _ => simp at ht_len
    rw [ht_empty, List.append_nil] at ht
    rw [← ht] at he
    have hmem : kp k e = true := List.mem_takeWhile_imp he
    exact bool_false_imp_ne_true hne hmem
  -- dropWhile p b ≠ []
  have h_dw_b_nonempty : ¬ (b.dropWhile (kp k)).isEmpty = true := by
    intro h
    have hempty : b.dropWhile (kp k) = ([] : List ℕ) := (isEmpty_true_iff_eq_nil _).mp h
    have h_all := List.dropWhile_eq_nil_iff.mp hempty
    exact bool_false_imp_ne_true hne (h_all e he)
  -- Unfold kcut on both sides
  show (b ++ suffix).takeWhile (kp k) ++
      (match (b ++ suffix).dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]) =
    b.takeWhile (kp k) ++
      (match b.dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h])
  rw [List.takeWhile_append, if_neg h_tw_b_len]
  rw [List.dropWhile_append, if_neg h_dw_b_nonempty]
  -- Goal: takeWhile p b ++ (match dropWhile p b ++ suffix ...) = takeWhile p b ++ (match dropWhile p b ...)
  -- Both extract the head of dropWhile p b
  rcases h_dw : b.dropWhile (kp k) with _ | ⟨hd, tl⟩
  · exfalso; apply h_dw_b_nonempty; rw [h_dw]; rfl
  · -- h_dw : b.dropWhile (kp k) = hd :: tl. Match RHS: [hd]. Match LHS: [(hd :: tl) ++ suffix head] = [hd].
    rw [List.cons_append]

/-- Helper: if all elements of `b` are `< k` and `suffix ≠ []`, then there exists
    nonempty `middle` with `kcut k (b ++ suffix) = b ++ middle`. -/
private lemma kcut_append_extends_of_no_boundary (k : ℕ) (b suffix : List ℕ)
    (hb : ∀ e ∈ b, e < k) (hsuf : suffix ≠ ([] : List ℕ)) :
    ∃ middle : List ℕ, middle ≠ ([] : List ℕ) ∧ kcut k (b ++ suffix) = b ++ middle := by
  have h_all_b : ∀ e ∈ b, kp k e = true := fun e he => by simp [kp, hb e he]
  have hb_tw : b.takeWhile (kp k) = b := takeWhile_all_eq _ _ h_all_b
  have hb_dw : b.dropWhile (kp k) = ([] : List ℕ) := dropWhile_all_eq _ _ h_all_b
  -- Define middle explicitly and prove the equality
  refine ⟨suffix.takeWhile (kp k) ++
      (match suffix.dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]), ?_, ?_⟩
  · -- middle ≠ []
    intro hm_empty
    rcases suffix with _ | ⟨hd, tl⟩
    · exact hsuf rfl
    · -- suffix = hd :: tl. Examine kp k hd.
      by_cases hpd : kp k hd = true
      · -- p hd = true → takeWhile (kp k) (hd::tl) = hd :: takeWhile (kp k) tl
        rw [List.takeWhile_cons, if_pos hpd] at hm_empty
        -- hm_empty : (hd :: takeWhile p tl) ++ (match ...) = []
        rw [List.cons_append] at hm_empty
        simp at hm_empty
      · -- p hd = false → takeWhile (kp k) (hd::tl) = [], dropWhile (kp k) (hd::tl) = hd :: tl
        -- match (hd :: tl) gives [hd]
        rw [List.takeWhile_cons, if_neg hpd] at hm_empty
        rw [List.dropWhile_cons, if_neg hpd] at hm_empty
        -- hm_empty : [] ++ match (hd :: tl) with [] => [] | h::_ => [h] = []
        rw [List.nil_append] at hm_empty
        simp at hm_empty
  · -- kcut k (b ++ suffix) = b ++ middle
    show (b ++ suffix).takeWhile (kp k) ++
        (match (b ++ suffix).dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]) =
      b ++ (suffix.takeWhile (kp k) ++
        (match suffix.dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]))
    rw [List.takeWhile_append, if_pos (by rw [hb_tw])]
    rw [List.dropWhile_append, if_pos (by rw [hb_dw]; rfl)]
    exact (List.append_assoc _ _ _)

/-- Helper: `profileLT (b ++ middle) b` when `middle ≠ []`.
    Both lists have `b` as common prefix; `(b++middle).length > b.length`. -/
private lemma profileLT_strict_extend (b middle : List ℕ)
    (hmid : middle ≠ ([] : List ℕ)) :
    profileLT (b ++ middle) b := by
  unfold profileLT
  have h_mid_len : 0 < middle.length := by
    rcases middle with _ | ⟨h, t⟩
    · exact absurd rfl hmid
    · simp
  right
  refine ⟨?_, ?_⟩
  · rw [show min (b ++ middle).length b.length = b.length from
        Nat.min_eq_right (by rw [List.length_append]; omega)]
    rw [List.take_append_of_le_length (Nat.le_refl _)]
  · rw [List.length_append]; omega

/-- Helper: if `decide (x < k) = true`, then `kcut k (x :: la) = x :: kcut k la`. -/
private lemma kcut_cons_of_lt (k x : ℕ) (la : List ℕ)
    (h : decide (x < k) = true) : kcut k (x :: la) = x :: kcut k la := by
  unfold kcut; simp only [List.takeWhile_cons, List.dropWhile_cons, h, if_true, List.cons_append]

/-- Helper: if `decide (x < k) ≠ true`, then `kcut k (x :: la) = [x]`. -/
private lemma kcut_cons_of_ge (k x : ℕ) (la : List ℕ)
    (h : ¬ decide (x < k) = true) : kcut k (x :: la) = [x] := by
  unfold kcut; simp only [List.takeWhile_cons, List.dropWhile_cons, if_neg h]; rfl

/-- Helper: `profileLT (x :: la) (x :: lb) ↔ profileLT la lb`.
    Proved via `List.lex_cons_iff` after unfolding takes. -/
private lemma profileLT_cons_iff (x : ℕ) (la lb : List ℕ) :
    profileLT (x :: la) (x :: lb) ↔ profileLT la lb := by
  unfold profileLT
  have hm : min (x :: la).length (x :: lb).length = min la.length lb.length + 1 := by
    simp only [List.length_cons]; omega
  -- Substitute min and take
  rw [hm]
  -- Now goal has: take (min la.length lb.length + 1) (x :: la) etc.
  -- This is defeq x :: la.take (min la.length lb.length)
  constructor
  · rintro (hlex | ⟨heq, hgtr⟩)
    · left
      have h1 : (x :: la).take (min la.length lb.length + 1) =
                 x :: la.take (min la.length lb.length) := rfl
      have h2 : (x :: lb).take (min la.length lb.length + 1) =
                 x :: lb.take (min la.length lb.length) := rfl
      rw [h1, h2] at hlex
      exact List.lex_cons_iff.mp hlex
    · right
      have h1 : (x :: la).take (min la.length lb.length + 1) =
                 x :: la.take (min la.length lb.length) := rfl
      have h2 : (x :: lb).take (min la.length lb.length + 1) =
                 x :: lb.take (min la.length lb.length) := rfl
      rw [h1, h2] at heq
      refine ⟨by injection heq, ?_⟩
      have hla : (x :: la).length = la.length + 1 := rfl
      have hlb : (x :: lb).length = lb.length + 1 := rfl
      omega
  · rintro (hlex | ⟨heq, hgtr⟩)
    · left
      have h1 : (x :: la).take (min la.length lb.length + 1) =
                 x :: la.take (min la.length lb.length) := rfl
      have h2 : (x :: lb).take (min la.length lb.length + 1) =
                 x :: lb.take (min la.length lb.length) := rfl
      rw [h1, h2]
      exact List.lex_cons_iff.mpr hlex
    · right
      have h1 : (x :: la).take (min la.length lb.length + 1) =
                 x :: la.take (min la.length lb.length) := rfl
      have h2 : (x :: lb).take (min la.length lb.length + 1) =
                 x :: lb.take (min la.length lb.length) := rfl
      rw [h1, h2]
      refine ⟨congrArg _ heq, ?_⟩
      have hla : (x :: la).length = la.length + 1 := rfl
      have hlb : (x :: lb).length = lb.length + 1 := rfl
      omega

/-- Helper: extract head relation from Lex on cons lists. -/
private lemma lex_cons_heads (h₁ : ℕ) (t₁ : List ℕ) (h₂ : ℕ) (t₂ : List ℕ)
    (h : List.Lex (· < ·) (h₁ :: t₁) (h₂ :: t₂)) :
    h₁ < h₂ ∨ h₁ = h₂ := by
  cases h with
  | rel hr => left; exact hr
  | cons hc => right; rfl

/-- Aux: Lex on equal-length takes → profileLEk. -/
private lemma profileLEk_of_lex_aux (k : ℕ) :
    ∀ (m : ℕ) (a b : List ℕ), m = min a.length b.length →
      List.Lex (· < ·) (a.take m) (b.take m) →
      profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b := by
  intro m
  induction m with
  | zero => intro a b _ h; cases h
  | succ n ih =>
    intro a b hm hlex
    rcases a with _ | ⟨a₀, la⟩
    · simp [List.length] at hm
    rcases b with _ | ⟨b₀, lb⟩
    · simp [List.length] at hm
    rw [show (a₀ :: la).take (n+1) = a₀ :: la.take n from rfl,
        show (b₀ :: lb).take (n+1) = b₀ :: lb.take n from rfl] at hlex
    rcases lex_cons_heads a₀ _ b₀ _ hlex with hlt | heq
    · -- a₀ < b₀: profileLT via lex rel at head.
      left; unfold profileLT; left
      by_cases hpa : decide (a₀ < k) = true
      · by_cases hpb : decide (b₀ < k) = true
        · rw [kcut_cons_of_lt _ _ _ hpa, kcut_cons_of_lt _ _ _ hpb]
          have hla : (a₀ :: kcut k la).length = (kcut k la).length + 1 := rfl
          have hlb : (b₀ :: kcut k lb).length = (kcut k lb).length + 1 := rfl
          have hm_pos : 1 ≤ min (a₀ :: kcut k la).length (b₀ :: kcut k lb).length := by omega
          rw [← Nat.sub_add_cancel hm_pos]
          exact List.Lex.rel hlt
        · rw [kcut_cons_of_lt _ _ _ hpa, kcut_cons_of_ge _ _ _ hpb]
          rw [show min (a₀ :: kcut k la).length ([b₀]).length = 1 from by simp [List.length]]
          exact List.Lex.rel hlt
      · have ha_ge : k ≤ a₀ := by
          by_contra h'; push_neg at h'; exact hpa (by simpa)
        have hpb : ¬ decide (b₀ < k) = true := by
          intro hbk; apply hpa
          have hb_lt : b₀ < k := by simpa using hbk
          have ha_lt : a₀ < k := Nat.lt_trans hlt hb_lt
          simpa
        rw [kcut_cons_of_ge _ _ _ hpa, kcut_cons_of_ge _ _ _ hpb]
        exact List.Lex.rel hlt
    · -- a₀ = b₀: cons case. Extract tail Lex via lex_cons_iff.
      subst heq
      have htail : List.Lex (· < ·) (la.take n) (lb.take n) :=
        List.lex_cons_iff.mp hlex
      by_cases hpa : decide (a₀ < k) = true
      · rw [kcut_cons_of_lt _ _ _ hpa, kcut_cons_of_lt _ _ _ hpa]
        have hn : n = min la.length lb.length := by simp [List.length] at hm; omega
        rcases ih la lb hn htail with hprof | heq
        · left; exact (profileLT_cons_iff a₀ (kcut k la) (kcut k lb)).mpr hprof
        · right; rw [heq]
      · right; rw [kcut_cons_of_ge _ _ _ hpa, kcut_cons_of_ge _ _ _ hpa]

/-- K-cut monotonicity. -/
lemma profileLEk_of_profileLT {k : ℕ} {a b : List ℕ}
    (h : profileLT a b) :
    profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b := by
  unfold profileLT at h
  rcases h with hlex | ⟨heq, hgtr⟩
  · exact profileLEk_of_lex_aux k (min a.length b.length) a b rfl hlex
  · -- Case 2: prefix extension. b is a strict prefix of a.
    -- a = b ++ suffix, suffix ≠ [].
    have hm : min a.length b.length = b.length := by omega
    rw [hm] at heq
    have hb_take : b.take b.length = b := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
    rw [hb_take] at heq
    -- a = b ++ suffix
    have ha_suffix : a = b ++ a.drop b.length := by
      have htd := List.take_append_drop b.length a
      rw [heq] at htd
      exact htd.symm
    have hsuf_ne : a.drop b.length ≠ ([] : List ℕ) := by
      intro h
      have ha_eq : a = b := by rw [ha_suffix, h, List.append_nil]
      subst ha_eq
      exact absurd hgtr (by omega)
    -- Branch on whether b has element ≥ k
    by_cases hb_ge : ∃ e ∈ b, k ≤ e
    · -- Boundary in b → kcut k a = kcut k b
      right
      rw [ha_suffix]
      exact kcut_append_eq_of_boundary k b _ hb_ge
    · -- No boundary in b → kcut k b = b, kcut k a = b ++ middle (middle ≠ [])
      push_neg at hb_ge
      left
      rw [ha_suffix]
      obtain ⟨middle, hmid_ne, hkcut_a⟩ := kcut_append_extends_of_no_boundary k b _ hb_ge hsuf_ne
      rw [hkcut_a]
      -- Also need kcut k b = b
      have hkcut_b : kcut k b = b := kcut_eq_self_of_all_lt k b hb_ge
      rw [hkcut_b]
      -- Goal: profileLT (b ++ middle) b, with middle ≠ []
      exact profileLT_strict_extend b middle hmid_ne

/-- **Pointwise ≤ on same-length lists → `List.Lex` or equal.**
    If `a.length = b.length` and every `a[i] ≤ b[i]`, then either all
    elements are equal (`a = b`) or the first differing position has
    `a[j] < b[j]` (giving `List.Lex (· < ·) a b`).
    Used for `normalize` monotonicity: dense ranks are ≤ original ranks. -/
lemma lex_of_pointwise_le (a b : List ℕ) (hlen : a.length = b.length)
    (hpw : ∀ i : Fin a.length, a.get i ≤ b.get (i.cast hlen)) :
    a = b ∨ List.Lex (· < ·) a b := by
  revert hpw hlen; revert b
  induction a with
  | nil =>
    intro b hlen hpw; left
    have : b.length = 0 := by rw [← hlen]; rfl
    exact (List.eq_nil_of_length_eq_zero this).symm
  | cons a₀ as ih =>
    intro b hlen hpw
    cases hb : b with
    | nil => rw [hb] at hlen; exact absurd hlen (by simp)
    | cons b₀ bs =>
    subst hb
    have h₀ : a₀ ≤ b₀ := hpw ⟨0, by simp⟩
    rcases Nat.lt_or_eq_of_le h₀ with hlt | heq
    · right; exact List.Lex.rel hlt
    · have hlen' : as.length = bs.length := by
        have : as.length + 1 = bs.length + 1 := by
          have := hlen; simp only [List.length_cons] at this; exact this
        omega
      have hpw' : ∀ i : Fin as.length, as.get i ≤ bs.get (i.cast hlen') := by
        intro i
        have hpos : i.val + 1 < (a₀ :: as).length := by
          have : (a₀ :: as).length = as.length + 1 := rfl; omega
        exact hpw ⟨i + 1, hpos⟩
      rcases ih bs hlen' hpw' with heq' | hlex
      · left; rw [heq', heq]
      · right; rw [heq]; exact List.Lex.cons hlex

/-- **Pointwise ≤ on same-length profiles → `profileLEk`.**
    If two rank-profiles have the same length and every element of the first
    is `≤` the corresponding element of the second, then `profileLEk k`
    holds for any `k`. This is the key lemma for **`normalize` monotonicity**
    (det:1463–1465): `normalize` preserves the rank tree (same profile length)
    and assigns dense ranks `≤` original ranks (`normalize_dense_rank_le`),
    so the normalized profile is pointwise `≤` the original, giving
    `profileLEk k (rp c' j) (rp c i)`.

    Proof: `lex_of_pointwise_le` gives `a = b ∨ List.Lex (· < ·) a b`.
    If `a = b`, kcuts are equal (`profileEqk`).
    If `List.Lex`, same length makes `profileLT` reduce to lex, then
    `profileLEk_of_profileLT` gives `profileLEk`. -/
lemma profileLEk_of_pointwise_le (a b : List ℕ) (k : ℕ) (hlen : a.length = b.length)
    (hpw : ∀ i : Fin a.length, a.get i ≤ b.get (i.cast hlen)) :
    profileLEk k a b := by
  rcases lex_of_pointwise_le a b hlen hpw with heq | hlex
  · right; rw [heq]
  · -- Same length → profileLT reduces to List.Lex on full lists
    -- profileLEk_of_profileLT gives profileLEk from profileLT
    have hprof : profileLT a b := by
      show a.take (min a.length b.length) < b.take (min a.length b.length) ∨ _
      rw [hlen]
      simp only [min_self, List.take_length]
      rw [show a.take b.length = a from List.take_of_length_le (by omega : a.length ≤ b.length)]
      left; exact hlex
    rcases profileLEk_of_profileLT hprof with hlt | heq
    · left; exact hlt
    · right; exact heq

/-- Step 1 (det:1454–1496): in every transition, the rank-profile of the
    tracked run-state cannot get worse w.r.t. the dominating rank's k-cut.

    This is the **within-component** version: if `q'` is at position `j ≤ i`
    and `q` is at position `i` in the SAME component, then `profileLEk`.

    The **cross-component** version (c' derived from c via the pipeline) requires
    proving that the rank tree structure is compatible — the profile comparison
    `profileLT (rp c' j) (rp c i)` follows from `j ≤ i` plus pipeline invariants.
    That is left as a hypothesis here (`hprof`); in the full soundness proof it
    comes from `rp_idx` + pipeline position tracking. -/
lemma profile_monotone {poolSize : ℕ}
    (c : Component Q poolSize) (ki : ℕ)
    {q q' : Q} (hq : q ∈ c.Q_t) (hq' : q' ∈ c.Q_t)
    (i : Fin c.arity) (hi : q ∈ c.sets i)
    (j : Fin c.arity) (hj : q' ∈ c.sets j)
    (hji : (j : ℕ) ≤ (i : ℕ)) :
    profileLEk ki (rankProfileOf c q' hq') (rankProfileOf c q hq) := by
  -- Step 1: idxOf q = some i, idxOf q' = some j (by disjointness uniqueness)
  have hidx_q : c.idxOf q = some i := by
    have h : ∃ k : Fin c.arity, q ∈ c.sets k := ⟨i, hi⟩
    show (if h : ∃ k : Fin c.arity, q ∈ c.sets k
          then some (Classical.choose h) else none) = some i
    rw [dif_pos h]
    apply congrArg
    exact c.idxOf_unique (Classical.choose_spec h) hi
  have hidx_q' : c.idxOf q' = some j := by
    have h : ∃ k : Fin c.arity, q' ∈ c.sets k := ⟨j, hj⟩
    show (if h : ∃ k : Fin c.arity, q' ∈ c.sets k
          then some (Classical.choose h) else none) = some j
    rw [dif_pos h]
    apply congrArg
    exact c.idxOf_unique (Classical.choose_spec h) hj
  -- Step 2: Reduce rankProfileOf to rankProfile at the indexed position.
  unfold rankProfileOf
  simp only [hidx_q, hidx_q']
  -- Step 3: j ≤ i → profileLEk ki (rp j) (rp i).
  rcases Nat.lt_or_eq_of_le hji with hj_lt_i | hj_eq_i
  · -- j < i: rp_idx gives profileLT, then profileLEk_of_profileLT gives the Or.
    exact profileLEk_of_profileLT ((rp_idx (c := c)).mp hj_lt_i)
  · -- j = i: kcuts trivially equal.
    right
    rw [Fin.eq_of_val_eq hj_eq_i]

/-- **Left-child profileLEk (hmono Gap 3: left-child case assembly).**
    If `m ≤ pos_i` and `k ≤ poolSize`, then appending the fresh left-child rank
    `poolSize + m` (which is `≥ k`) to `rankProfile c m` gives a profile that is
    `profileLEk k` `rankProfile c pos_i`.

    *Proof:* `profileLEk_append_ge` (fresh rank ≥ k) + `rp_idx`/`profileLEk_refl`
    (position monotonicity `m ≤ pos_i`) + `profileLEk_trans`. -/
lemma leftChild_profileLEk {poolSize : ℕ} (c : Component Q poolSize)
    (k : ℕ) (m pos_i : Fin c.arity)
    (hm_le : (m : ℕ) ≤ (pos_i : ℕ)) (hk_pool : k ≤ poolSize) :
    profileLEk k (rankProfile c m ++ [poolSize + (m : ℕ)])
                 (rankProfile c pos_i) := by
  have h_fresh_ge : k ≤ poolSize + (m : ℕ) := by omega
  have h_append : profileLEk k (rankProfile c m ++ [poolSize + (m : ℕ)])
                               (rankProfile c m) :=
    profileLEk_append_ge h_fresh_ge
  have h_mono : profileLEk k (rankProfile c m) (rankProfile c pos_i) := by
    rcases Nat.lt_or_eq_of_le hm_le with hm_lt | hm_eq
    · exact profileLEk_of_profileLT ((rp_idx (c := c)).mp hm_lt)
    · rw [← Fin.eq_of_val_eq hm_eq]; exact profileLEk_refl k _
  exact profileLEk_trans k h_append h_mono

/-- **hmono Gap 1: normalize monotonicity (det:1462–1466).** If two components
    share the same arity, have the same parent structure, and the second's ranks
    are pointwise `≤` the first's, then the second's `rankProfile` is
    `profileLEk k ≤` the first's.

    This is the key lemma for the `normalize` step: the thesis says
    "for `normalize` this is easy to see, because by definition it must preserve
    the relative ordering and only closes the unused rank 'gaps' after removal
    of empty sets and eventual merges. Hence it can make a rank profile only
    lexicographically smaller in each position by reassigning ranks, without
    changing the length."

    *Proof:* Strong induction on `c_orig.arity - ((j : ℕ) + 1)` — a measure that
    strictly decreases when walking up the parent chain (the parent is strictly
    to the right, by `parent_right_of`). At each step, we `case` on
    `c_orig.parent j`:
      - If `none`: both `rankProfile`s are singletons `[rank j]` (by
        `rankProfile_root`). Their single elements satisfy `≤` by `h_rank_le`.
      - If `some p`: `rankProfile c j = rankProfile c p ++ [rank j]` (by
        `rankProfile_cons_parent`). Apply IH to position `p` (measure
        decreases), then check the prefix (by IH) and the last element
        (by `h_rank_le`).
    Finally `profileLEk_of_pointwise_le` closes the goal. -/
lemma normalize_profile_le {poolSize : ℕ} (c_orig c_norm : Component Q poolSize)
    (h_arity : c_orig.arity = c_norm.arity)
    (h_rank_le : ∀ i : Fin c_orig.arity,
      (c_norm.rank (i.cast h_arity) : ℕ) ≤ (c_orig.rank i : ℕ))
    (h_parent : ∀ i : Fin c_orig.arity,
      c_norm.parent (i.cast h_arity) = Option.map (Fin.cast h_arity) (c_orig.parent i))
    (k : ℕ) (i : Fin c_orig.arity) :
    profileLEk k (rankProfile c_norm (i.cast h_arity)) (rankProfile c_orig i) := by
  -- Helper: there exist list witnesses `rp_n` and `rp_o` for the two
  -- rank-profiles that share the same length and are pointwise `≤`.
  -- Proven by strong induction on `c_orig.arity - ((j : ℕ) + 1)`.
  have rp_corr :
      ∀ (m : ℕ) (j : Fin c_orig.arity),
        c_orig.arity - ((j : ℕ) + 1) = m →
        ∃ (rp_n rp_o : List ℕ) (hLen : rp_n.length = rp_o.length),
          rankProfile c_norm (j.cast h_arity) = rp_n ∧
          rankProfile c_orig j = rp_o ∧
          ∀ (k' : Fin rp_n.length), rp_n.get k' ≤ rp_o.get (k'.cast hLen) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' hm' j hj_eq
    by_cases hpar_o : c_orig.parent j = none
    · -- Case A: `parent j = none`. By `h_parent`, `parent (j.cast) = none` too.
      have hpar_n : c_norm.parent (j.cast h_arity) = none := by
        rw [h_parent, hpar_o, Option.map_none]
      have h_rn : rankProfile c_norm (j.cast h_arity) = [(c_norm.rank (j.cast h_arity) : ℕ)] :=
        rankProfile_root c_norm hpar_n
      have h_ro : rankProfile c_orig j = [(c_orig.rank j : ℕ)] :=
        rankProfile_root c_orig hpar_o
      refine ⟨[(c_norm.rank (j.cast h_arity) : ℕ)], [(c_orig.rank j : ℕ)], rfl, h_rn, h_ro, ?_⟩
      intro k'
      -- `k' : Fin [(rank j')].length = Fin 1`. The only valid index is `0`
      -- (by `Fin.eq_zero`); after substitution, both `.get` operations reduce
      -- (defeq) to the head value of the corresponding singleton, leaving
      -- `rank j' ≤ rank j`, which is exactly `h_rank_le j`.
      have h_len : 0 < [↑(c_norm.rank (Fin.cast h_arity j))].length := by simp
      have hk0 : k'.val = 0 := by
        have h1 : [↑(c_norm.rank (Fin.cast h_arity j))].length = 1 := by simp
        have hlt : k'.val < 1 := by rw [← h1]; exact k'.isLt
        omega
      have hk'_eq : k' = ⟨0, h_len⟩ := by ext; exact hk0
      subst hk'_eq
      exact h_rank_le j
    · -- Case B: `parent j = some p`. By `h_parent`, `parent (j.cast) = some (p.cast)`.
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists.mp hpar_o
      have hpar_o : c_orig.parent j = some p := hp.symm
      have _hjp : (j : ℕ) < (p : ℕ) := parent_right_of c_orig hpar_o
      have hpar_n : c_norm.parent (j.cast h_arity) = some (p.cast h_arity) := by
        rw [h_parent, hpar_o, Option.map_some]
      -- Measure decreases: `p > j` ⟹ `c.arity - (p+1) < c.arity - (j+1)`.
      have hpm : c_orig.arity - ((p : ℕ) + 1) < c_orig.arity - ((j : ℕ) + 1) := by omega
      have hpm' : c_orig.arity - ((p : ℕ) + 1) < m' := by omega
      -- Apply IH to `p` (with `p.cast` in `c_norm`).
      have h_ih := hm' (c_orig.arity - ((p : ℕ) + 1)) hpm' p (by rfl)
      obtain ⟨rp_n', rp_o', hLen', h_rn', h_ro', hpw'⟩ := h_ih
      -- Decompose via `rankProfile_cons_parent`.
      have h_rn_eq : rankProfile c_norm (j.cast h_arity) =
          rankProfile c_norm (p.cast h_arity) ++ [(c_norm.rank (j.cast h_arity) : ℕ)] :=
        rankProfile_cons_parent c_norm hpar_n
      have h_ro_eq : rankProfile c_orig j =
          rankProfile c_orig p ++ [(c_orig.rank j : ℕ)] :=
        rankProfile_cons_parent c_orig hpar_o
      rw [h_rn'] at h_rn_eq
      rw [h_ro'] at h_ro_eq
      -- Length extension equality used in this case.
      have h_len_ext : (rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)]).length =
                       (rp_o' ++ [(c_orig.rank j : ℕ)]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      -- Construct the combined witness.
      refine ⟨rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)],
              rp_o' ++ [(c_orig.rank j : ℕ)],
              h_len_ext, h_rn_eq, h_ro_eq, ?_⟩
      intro k'
      -- `k' : Fin (rp_n'.length + 1)`. Split on prefix vs last index.
      have hk_cast_val : (k'.cast h_len_ext).val = k'.val := rfl
      have h_ext_len : (rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)]).length = rp_n'.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hk_end : k'.val ≤ rp_n'.length := by
        have hlt := k'.isLt; omega
      rcases Nat.lt_or_eq_of_le hk_end with hk_prefix | hk_last
      · -- Prefix case: `(rp_n' ++ [_]).get k' = rp_n'.get ⟨k'.val, hk_prefix⟩`.
        have hk_prefix_o : (k'.cast h_len_ext).val < rp_o'.length := by
          -- `(k'.cast h_len_ext).val = k'.val` (by `hk_cast_val`),
          -- `k'.val < rp_n'.length` (by `hk_prefix`),
          -- `rp_n'.length = rp_o'.length` (by `hLen'`).
          -- omega closes the chain.
          have h1 := hk_cast_val
          have h2 := hLen'
          have h3 := hk_prefix
          omega
        have h_get_n : (rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)]).get k' =
            rp_n'.get ⟨k'.val, hk_prefix⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_prefix]
          rfl
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            rp_o'.get ⟨(k'.cast h_len_ext).val, hk_prefix_o⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_prefix_o]
          rfl
        rw [h_get_n, h_get_o]
        -- Bridge via `hLen'`: `(⟨k'.val, hk_prefix⟩ : Fin rp_n'.length).cast hLen'`
        -- equals `⟨(k'.cast h_len_ext).val, hk_prefix_o⟩` (same `.val`, proofs
        -- are irrelevant), so we can apply `hpw'`.
        have hk_o_cast : ⟨(k'.cast h_len_ext).val, hk_prefix_o⟩ =
            (⟨k'.val, hk_prefix⟩ : Fin rp_n'.length).cast hLen' := by
          apply Fin.ext
          rw [hk_cast_val]
          rfl
        rw [hk_o_cast]
        exact hpw' ⟨k'.val, hk_prefix⟩
      · -- Last case: `k'.val = rp_n'.length`. The `.get` is the appended last cell.
        have hk_val_eq : k'.val = rp_n'.length := hk_last
        have hk_val_eq_o : (k'.cast h_len_ext).val = rp_o'.length := by
          -- `omega` chain: `(k'.cast h_len_ext).val = k'.val`, `k'.val = rp_n'.length`,
          -- `rp_n'.length = rp_o'.length`.
          have h1 := hk_cast_val
          have h2 := hLen'
          have h3 := hk_val_eq
          omega
        have h_le_n : rp_n'.length ≤ k'.val := by omega
        have h_le_o : rp_o'.length ≤ (k'.cast h_len_ext).val := by omega
        -- Both `(l ++ [a])[i]'proof` reduce (defeq) to `a` when `i = l.length`,
        -- but `rw` chokes on the dependent `proof` term; `simp only` handles it
        -- (via `@[congr]` lemmas for dependent types).
        have h_get_n : (rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)]).get k' =
            (c_norm.rank (j.cast h_arity) : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right h_le_n]
          have h_sub : k'.val - rp_n'.length = 0 := by omega
          simp only [h_sub]
          rfl
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            (c_orig.rank j : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right h_le_o]
          have h_sub : (k'.cast h_len_ext).val - rp_o'.length = 0 := by omega
          simp only [h_sub]
          rfl
        rw [h_get_n, h_get_o]
        exact h_rank_le j
  -- Apply `rp_corr` to `i`.
  obtain ⟨rp_n, rp_o, hLen, h_rn, h_ro, hpw⟩ :=
    rp_corr (c_orig.arity - ((i : ℕ) + 1)) i (by rfl)
  rw [h_rn, h_ro]
  exact profileLEk_of_pointwise_le rp_n rp_o k hLen hpw

/-- **Chain-restricted cross-component profileLEk.** Like `cross_component_profileLEk`
    but the rank/parent correspondence hypotheses only need to hold for positions
    satisfying a predicate `P` (the chain), with `h_parent_stays` ensuring the
    recursion stays within `P`. Used by `hmono_step` ANC <k case where `ψ` (RC
    position) is only established for `<k`-rank positions. -/
lemma cross_component_profileLEk_chain {poolSize_o poolSize_n : ℕ}
    (c_orig : Component Q poolSize_o) (c_norm : Component Q poolSize_n)
    (ψ : Fin c_orig.arity → Fin c_norm.arity)
    (P : Fin c_orig.arity → Prop)
    (h_rank_le : ∀ j : Fin c_orig.arity, P j →
      (c_norm.rank (ψ j) : ℕ) ≤ (c_orig.rank j : ℕ))
    (h_parent : ∀ j : Fin c_orig.arity, P j →
      c_norm.parent (ψ j) = Option.map ψ (c_orig.parent j))
    (h_parent_stays : ∀ j : Fin c_orig.arity, P j →
      ∀ q : Fin c_orig.arity, c_orig.parent j = some q → P q)
    (k : ℕ) (p : Fin c_orig.arity) (hP_p : P p) :
    profileLEk k (rankProfile c_norm (ψ p)) (rankProfile c_orig p) := by
  have rp_corr :
      ∀ (m : ℕ) (j : Fin c_orig.arity),
        c_orig.arity - ((j : ℕ) + 1) = m → P j →
        ∃ (rp_n rp_o : List ℕ) (hLen : rp_n.length = rp_o.length),
          rankProfile c_norm (ψ j) = rp_n ∧
          rankProfile c_orig j = rp_o ∧
          ∀ (k' : Fin rp_n.length), rp_n.get k' ≤ rp_o.get (k'.cast hLen) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' hm' j hj_eq hPj
    by_cases hpar_o : c_orig.parent j = none
    · have hpar_n : c_norm.parent (ψ j) = none := by
        rw [h_parent j hPj, hpar_o, Option.map_none]
      have h_rn : rankProfile c_norm (ψ j) = [(c_norm.rank (ψ j) : ℕ)] :=
        rankProfile_root c_norm hpar_n
      have h_ro : rankProfile c_orig j = [(c_orig.rank j : ℕ)] :=
        rankProfile_root c_orig hpar_o
      refine ⟨[(c_norm.rank (ψ j) : ℕ)], [(c_orig.rank j : ℕ)], rfl, h_rn, h_ro, ?_⟩
      intro k'
      simp only [List.length_singleton, List.get_eq_getElem, List.getElem_singleton]
      exact h_rank_le j hPj
    · obtain ⟨p_o, hpar_o_some⟩ := Option.ne_none_iff_exists.mp hpar_o
      have hpar_o_eq : c_orig.parent j = some p_o := hpar_o_some.symm
      have hP_p_o : P p_o := h_parent_stays j hPj p_o hpar_o_eq
      have hpar_n : c_norm.parent (ψ j) = some (ψ p_o) := by
        rw [h_parent j hPj, hpar_o_eq]; simp [Option.map]
      have h_rn : rankProfile c_norm (ψ j) =
          rankProfile c_norm (ψ p_o) ++ [(c_norm.rank (ψ j) : ℕ)] :=
        rankProfile_cons_parent c_norm hpar_n
      have h_ro : rankProfile c_orig j =
          rankProfile c_orig p_o ++ [(c_orig.rank j : ℕ)] :=
        rankProfile_cons_parent c_orig hpar_o_eq
      have hp_right : (j : ℕ) < (p_o : ℕ) := parent_right_of c_orig hpar_o_eq
      have hm'_par : c_orig.arity - ((p_o : ℕ) + 1) < m' := by omega
      obtain ⟨rp_n', rp_o', hLen', h_rn', h_ro', hpw'⟩ :=
        hm' _ hm'_par p_o rfl hP_p_o
      have h_rn_eq : rankProfile c_norm (ψ j) =
          rp_n' ++ [(c_norm.rank (ψ j) : ℕ)] := by rw [h_rn, h_rn']
      have h_ro_eq : rankProfile c_orig j =
          rp_o' ++ [(c_orig.rank j : ℕ)] := by rw [h_ro, h_ro']
      have h_len_ext : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length =
                       (rp_o' ++ [(c_orig.rank j : ℕ)]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      refine ⟨rp_n' ++ [(c_norm.rank (ψ j) : ℕ)],
              rp_o' ++ [(c_orig.rank j : ℕ)],
              h_len_ext, h_rn_eq, h_ro_eq, ?_⟩
      intro k'
      have hk_end : k'.val ≤ rp_n'.length := by
        have : k'.val < (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length := k'.isLt
        simp only [List.length_append, List.length_singleton] at this; omega
      rcases Nat.lt_or_eq_of_le hk_end with hk_prefix | hk_last
      · have h_get_n : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).get k' =
          rp_n'.get ⟨k'.val, hk_prefix⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_prefix]; rfl
        have hk_o_lt : (k'.cast h_len_ext).val < rp_o'.length := by
          have : (k'.cast h_len_ext).val = k'.val := rfl; rw [this]; omega
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            rp_o'.get ⟨(k'.cast h_len_ext).val, hk_o_lt⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_o_lt]; rfl
        rw [h_get_n, h_get_o]
        have hk_o_cast : ⟨(k'.cast h_len_ext).val, hk_o_lt⟩ =
            (⟨k'.val, hk_prefix⟩ : Fin rp_n'.length).cast hLen' := by
          apply Fin.ext; rfl
        rw [hk_o_cast]; exact hpw' ⟨k'.val, hk_prefix⟩
      · have h_get_n : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).get k' =
            (c_norm.rank (ψ j) : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right (by omega)]; simp
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            (c_orig.rank j : ℕ) := by
          have h_cast_val : (k'.cast h_len_ext).val = k'.val := rfl
          have h_ge : rp_o'.length ≤ (k'.cast h_len_ext).val := by
            rw [h_cast_val, hk_last, hLen']
          rw [List.get_eq_getElem, List.getElem_append_right h_ge]; simp
        rw [h_get_n, h_get_o]; exact h_rank_le j hPj
  obtain ⟨rp_n, rp_o, hLen, h_rn, h_ro, hpw⟩ :=
    rp_corr (c_orig.arity - ((p : ℕ) + 1)) p (by rfl) hP_p
  rw [h_rn, h_ro]
  exact profileLEk_of_pointwise_le rp_n rp_o k hLen hpw

/-- **Cross-component profileLEk (hmono Gap 3: step monotonicity core).**
    Generalization of `normalize_profile_le` to components with DIFFERENT arities,
    using a correspondence function `ψ : Fin c_orig.arity → Fin c_norm.arity`.

    If `ψ` maps positions in `c_orig` to positions in `c_norm` such that:
    - ranks are pointwise ≤: `c_norm.rank (ψ j) ≤ c_orig.rank j`
    - parents are preserved: `c_norm.parent (ψ j) = Option.map ψ (c_orig.parent j)`

    then `profileLEk k (rankProfile c_norm (ψ p)) (rankProfile c_orig p)`.

    *Proof:* Same induction as `normalize_profile_le` on `c_orig.arity - ((p : ℕ) + 1)`. -/
lemma cross_component_profileLEk {poolSize_o poolSize_n : ℕ}
    (c_orig : Component Q poolSize_o) (c_norm : Component Q poolSize_n)
    (ψ : Fin c_orig.arity → Fin c_norm.arity)
    (h_rank_le : ∀ j : Fin c_orig.arity,
      (c_norm.rank (ψ j) : ℕ) ≤ (c_orig.rank j : ℕ))
    (h_parent : ∀ j : Fin c_orig.arity,
      c_norm.parent (ψ j) = Option.map ψ (c_orig.parent j))
    (k : ℕ) (p : Fin c_orig.arity) :
    profileLEk k (rankProfile c_norm (ψ p)) (rankProfile c_orig p) := by
  have rp_corr :
      ∀ (m : ℕ) (j : Fin c_orig.arity),
        c_orig.arity - ((j : ℕ) + 1) = m →
        ∃ (rp_n rp_o : List ℕ) (hLen : rp_n.length = rp_o.length),
          rankProfile c_norm (ψ j) = rp_n ∧
          rankProfile c_orig j = rp_o ∧
          ∀ (k' : Fin rp_n.length), rp_n.get k' ≤ rp_o.get (k'.cast hLen) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' hm' j hj_eq
    by_cases hpar_o : c_orig.parent j = none
    · -- Root case
      have hpar_n : c_norm.parent (ψ j) = none := by
        rw [h_parent, hpar_o, Option.map_none]
      have h_rn : rankProfile c_norm (ψ j) = [(c_norm.rank (ψ j) : ℕ)] :=
        rankProfile_root c_norm hpar_n
      have h_ro : rankProfile c_orig j = [(c_orig.rank j : ℕ)] :=
        rankProfile_root c_orig hpar_o
      refine ⟨[(c_norm.rank (ψ j) : ℕ)], [(c_orig.rank j : ℕ)], rfl, h_rn, h_ro, ?_⟩
      intro k'
      simp only [List.length_singleton, List.get_eq_getElem,
                 List.getElem_singleton]
      exact h_rank_le j
    · -- Non-root: parent exists
      have hpar_o_ne : c_orig.parent j ≠ none := hpar_o
      obtain ⟨p_o, hpar_o_some⟩ := Option.ne_none_iff_exists.mp hpar_o_ne
      -- hpar_o_some : some p_o = c_orig.parent j (backwards)
      have hpar_o_eq : c_orig.parent j = some p_o := hpar_o_some.symm
      have hpar_n : c_norm.parent (ψ j) = some (ψ p_o) := by
        rw [h_parent, hpar_o_eq]
        simp [Option.map]
      have h_rn : rankProfile c_norm (ψ j) =
          rankProfile c_norm (ψ p_o) ++ [(c_norm.rank (ψ j) : ℕ)] :=
        rankProfile_cons_parent c_norm hpar_n
      have h_ro : rankProfile c_orig j =
          rankProfile c_orig p_o ++ [(c_orig.rank j : ℕ)] :=
        rankProfile_cons_parent c_orig hpar_o_eq
      -- Measure decreases: (j : ℕ) < (p_o : ℕ) by parent_right_of
      have hp_right : (j : ℕ) < (p_o : ℕ) := parent_right_of c_orig hpar_o_eq
      have hm'_par : c_orig.arity - ((p_o : ℕ) + 1) < m' := by omega
      obtain ⟨rp_n', rp_o', hLen', h_rn', h_ro', hpw'⟩ :=
        hm' _ hm'_par p_o rfl
      have h_rn_eq : rankProfile c_norm (ψ j) =
          rp_n' ++ [(c_norm.rank (ψ j) : ℕ)] := by rw [h_rn, h_rn']
      have h_ro_eq : rankProfile c_orig j =
          rp_o' ++ [(c_orig.rank j : ℕ)] := by rw [h_ro, h_ro']
      have h_len_ext : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length =
                       (rp_o' ++ [(c_orig.rank j : ℕ)]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      refine ⟨rp_n' ++ [(c_norm.rank (ψ j) : ℕ)],
              rp_o' ++ [(c_orig.rank j : ℕ)],
              h_len_ext, h_rn_eq, h_ro_eq, ?_⟩
      intro k'
      have h_n_len : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length = rp_n'.length + 1 := by
        simp [List.length_append]
      have hk_end : k'.val ≤ rp_n'.length := by
        have : k'.val < (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length := k'.isLt
        simp only [List.length_append, List.length_singleton] at this
        omega
      rcases Nat.lt_or_eq_of_le hk_end with hk_prefix | hk_last
      · have h_get_n : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).get k' =
          rp_n'.get ⟨k'.val, hk_prefix⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_prefix]; rfl
        have hk_o_lt : (k'.cast h_len_ext).val < rp_o'.length := by
          have : (k'.cast h_len_ext).val = k'.val := rfl
          rw [this]; omega
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            rp_o'.get ⟨(k'.cast h_len_ext).val, hk_o_lt⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_o_lt]; rfl
        rw [h_get_n, h_get_o]
        have hk_o_cast : ⟨(k'.cast h_len_ext).val, hk_o_lt⟩ =
            (⟨k'.val, hk_prefix⟩ : Fin rp_n'.length).cast hLen' := by
          apply Fin.ext; rfl
        rw [hk_o_cast]; exact hpw' ⟨k'.val, hk_prefix⟩
      · have h_get_n : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).get k' =
          (c_norm.rank (ψ j) : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right (by omega)]
          simp
        have hk_o_ge : rp_o'.length ≤ (k'.cast h_len_ext).val := by
          have : (k'.cast h_len_ext).val = k'.val := rfl
          rw [this]; omega
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            (c_orig.rank j : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right hk_o_ge]
          simp
        rw [h_get_n, h_get_o]
        exact h_rank_le j
  obtain ⟨rp_n, rp_o, hLen, h_rn, h_ro, hpw⟩ :=
    rp_corr (c_orig.arity - ((p : ℕ) + 1)) p (by rfl)
  rw [h_rn, h_ro]
  exact profileLEk_of_pointwise_le rp_n rp_o k hLen hpw

/-- Step 2 (det:1498–1506): finitely many rank-profiles → the k-cut eventually
    stabilizes. After some `i₀`, `pᵢ =_k pᵢ₊₁` for all `i > i₀`.

    *Proof idea:* The k-cut `kcut k (profiles i)` is a list with elements
    in `{0, …, poolSize-1}` and length ≤ `arity`. There are finitely many such
    lists. Under the non-increasing `⪰_k` order (Step 1), a non-increasing
    sequence over a finite set must eventually be constant (no infinite strict
    decreasing chain in a finite partial order).

    *Implementation:* We use an auxiliary lemma `aux_mono_bounded_stabilizes`
    (a non-decreasing ℕ-sequence bounded by `M` stabilizes by step `M`) applied
    to the rank-decrease counter `μ(i) := #{j < i | strict decrease at j}`.
    Each strict decrease introduces a fresh k-cut value (the no-cycle
    property, proven via `profileRank` which strictly decreases on
    `profileLT`), so `μ` is bounded by the size of the (finite) set of
    valid k-cuts. -/
lemma profile_stabilizes
    (profiles : ℕ → List ℕ) (k : ℕ) (bound : ℕ)
    (hmono : ∀ i, profileLEk k (profiles (i + 1)) (profiles i))
    (hbounded : ∀ i, (kcut k (profiles i)).length ≤ bound ∧
                      ∀ r ∈ kcut k (profiles i), r ≤ bound + k) :
    ∃ i₀, ∀ i ≥ i₀, profileEqk k (profiles i) (profiles (i + 1)) := by
  classical
  -- Let `c i := kcut k (profiles i)` and `r i := profileRank bound (bound+k) (c i)`.
  -- `profileRank` is a strict-order embedding: `profileLT a b → rank a < rank b`.
  -- Combined with `hmono` (each step is `≤_k`), `r` is non-increasing.
  -- Since `r` is bounded, it stabilizes (`aux_anti_bounded_stabilizes`).
  -- When `r` stabilizes, `c` cannot strictly decrease (else `r` would), so `c` stabilizes.

  -- Each step: `c(i+1) = c(i)` (rank unchanged) or `profileLT (c(i+1)) (c(i))`
  -- (rank strictly decreases). So the rank is non-increasing.
  have h_rank_anti : ∀ i,
      profileRank bound (bound + k) (kcut k (profiles (i+1))) ≤
      profileRank bound (bound + k) (kcut k (profiles i)) := by
    intro i
    rcases hmono i with hlt | heq
    · exact le_of_lt (profileLT_rank bound (bound + k) hlt
          (hbounded (i+1)).1 (hbounded i).1
          (hbounded (i+1)).2 (hbounded i).2)
    · rw [heq]

  -- The rank is bounded above by `(bound+k+2)^bound`.
  have h_rank_bdd : ∀ i,
      profileRank bound (bound + k) (kcut k (profiles i)) < (bound + k + 2) ^ bound := by
    intro i
    exact profileRank_bound bound (bound + k) (kcut k (profiles i)) (hbounded i).1 (hbounded i).2

  -- `r` is a non-increasing ℕ-sequence bounded above; it stabilizes.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i ≥ i₀,
      profileRank bound (bound + k) (kcut k (profiles (i+1))) =
      profileRank bound (bound + k) (kcut k (profiles i)) :=
    aux_anti_bounded_stabilizes
      (fun i => profileRank bound (bound + k) (kcut k (profiles i)))
      0 ((bound + k + 2) ^ bound - 1)
      h_rank_anti
      (fun i => Nat.zero_le _)
      (fun i => Nat.le_pred_of_lt (h_rank_bdd i))

  -- When `r` stabilizes, `c` cannot strictly decrease, so `c` is also stable.
  refine ⟨i₀, fun i hi => ?_⟩
  rcases hmono i with hlt | heq
  · exfalso
    have hrank_strict :=
      profileLT_rank bound (bound + k) hlt
        (hbounded (i+1)).1 (hbounded i).1 (hbounded (i+1)).2 (hbounded i).2
    have hrank_eq := hi₀ i hi
    exact Nat.lt_irrefl _ (lt_of_le_of_lt (by omega) hrank_strict)
  · exact heq.symm

/-! ## Run-tracking infrastructure (det:1428–1433)

The soundness proof starts by fixing an accepting NBA run ρ = q₀q₁q₂… and
tracking it through the DPA's macro-state levels. This section defines the
run-tracking machinery that connects the NBA run to the macro-state pipeline.

**Key pieces (thesis det:1428–1433):**
1. The accepting run `ρ : ℕ → Q` (from `ωAcceptor.Accepts`).
2. The macro-state sequence `cᵢ : Component Q poolSize` (from initial state + transitions).
3. The run-containment invariant `qᵢ ∈ Q_{cᵢ}` (proven by induction).
4. The profile sequence `pᵢ = rankProfile cᵢ (idx qᵢ)` (derived from containment).
-/

/-- Extract the accepting run from `ωAcceptor.Accepts`.

    Thesis (det:1428): "Let ρ=q₀q₁… be an accepting run of A on w."

    cslib's `Accepts (Buchi) := ∃ ss, Run ∧ ∃ᶠ k in atTop, ss k ∈ accept`.
    We destructure this to get the run sequence `ρ`, its start condition, its
    transition condition, and the infinite-acceptance condition. -/
noncomputable def acceptingRun (nba : NA.Buchi Q Symbol)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    Cslib.ωSequence Q :=
  Classical.choose haccept

/-- The accepting run starts in the NBA's initial set. -/
lemma acceptingRun_start (nba : NA.Buchi Q Symbol)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    (acceptingRun nba w haccept) 0 ∈ nba.start := by
  have h := Classical.choose_spec haccept
  show (Classical.choose haccept) 0 ∈ nba.start
  exact h.1.start

/-- The accepting run satisfies the transition relation at each step. -/
lemma acceptingRun_trans (nba : NA.Buchi Q Symbol)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ∀ i, nba.Tr ((acceptingRun nba w haccept) i) (w i)
                    ((acceptingRun nba w haccept) (i + 1)) := by
  intro i
  have h := Classical.choose_spec haccept
  exact h.1.trans i

/-- The accepting run visits accepting states infinitely often. -/
lemma acceptingRun_inf_accept (nba : NA.Buchi Q Symbol)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ∃ᶠ k in Filter.atTop, (acceptingRun nba w haccept) k ∈ nba.accept := by
  have h := Classical.choose_spec haccept
  exact h.2
/-! ## Tree-preserving macro-state sequence (R4 foundation) -/

/-- The macro-state sequence: `c₀ = initialComponent`, `c_{i+1} = transition`.

    Thesis (det:1429–1430): "Take the run of B on w and consider its sequence
    of ranked slices s₀, s₁, … with sᵢ = (αᵢ, tᵢ)."

    The macro-state's arity changes at each step (prune may drop entries),
    so we use `∃ n, Component Q n` to package the component with its pool size. -/
structure MacroStateAt (Q : Type*) where
  poolSize : ℕ
  comp : Component Q poolSize

/-- Tree-preserving `macroTransition` (R4): like `macroTransition_broken` but uses
    `msComponentTransition` (normalize + preSliceToComponent_normalize),
    producing a `Component` whose `rank i = (ns.get i).r` (the slice's `.r`
    field, NOT `id`). The rank tree is preserved, so `rankProfile` is a
    multi-element rank-tree path. This is the transition the soundness refactor
    (R5) switches to. -/
noncomputable def macroTransition (nba : NA.Buchi Q Symbol)
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length) :
    MacroStateAt Q :=
  ⟨(normalize (prune (step nba ms.comp x)).slice).length,
   msComponentTransition nba ms.comp x hpos⟩

/-- The tree-preserving macro-state sequence. -/
noncomputable def macroStateSeq (nba : NA.Buchi Q Symbol)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ℕ → MacroStateAt Q
  | 0 => ms0
  | n + 1 =>
    let prev := macroStateSeq nba ms0 w htrans n
    macroTransition nba prev (w n) (htrans n prev)

/-- `macroStateSeq (n+1)` is obtained from `macroStateSeq n` via
    `macroTransition`. -/
lemma macroStateSeq_succ (nba : NA.Buchi Q Symbol)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) :
    macroStateSeq nba ms0 w htrans (n + 1) =
    macroTransition nba (macroStateSeq nba ms0 w htrans n) (w n)
      (htrans n (macroStateSeq nba ms0 w htrans n)) := by
  simp only [macroStateSeq, macroTransition]

/-- **Tree-model rank (R4 core):** for `c' = macroTransition ms x hpos`,
    `(c').comp.rank i = ((normalize_broken (prune (step ms.comp x)).slice).get i).r` —
    the rank is the slice's `.r` field (the order-respecting bijection from
    `normalize_broken`), NOT `id`. This is the tree-model replacement for the flat
    `macroStateSeq_broken_rank_eq_val` (`rank = id`): since `.r` is not necessarily
    increasing, the rank tree (`parent i = nearest j > i with rank j < rank i`)
    is non-trivial and `rankProfile` is a multi-element path. Proven by unfolding
    `macroTransition`/`msComponentTransition_broken`/`preSliceToComponent_normalize`
    to `preSliceToComponent_broken` and applying `preSliceToComponent_rank_eq`. -/
lemma macroTransition_rank_eq_r (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length)
    (i : Fin (macroTransition nba ms x hpos).comp.arity) :
    ((macroTransition nba ms x hpos).comp.rank i : ℕ) =
      ((normalize (prune (step nba ms.comp x)).slice).get
        (i : Fin (normalize (prune (step nba ms.comp x)).slice).length)).r := by
  rfl

/-! ## Run-containment invariant (det:1432–1433)

The key invariant: at each step `i`, the run's current state `ρᵢ` is in the
union of sets of the macro-state `cᵢ` (i.e., `ρᵢ ∈ Q_{cᵢ}`).

**Base case (det:1428):** `ρ₀ ∈ nba.start = Q₀ ⊆ Q_{c₀}`.

**Inductive step:** if `q ∈ Q_t` and `Tr(q, wᵢ, q')`, then `q' ∈ Q_{t'}`.
Proof: `q' ∈ setImage(Q_t, wᵢ) = ∪_j reducedSucc(S_j)` (by
`reducedSucc_union_eq_image`). So `q'` is in some `reducedSucc(S_k)`,
hence in a left/right child of position `k` in the step output.
After prune (keeps non-empty children), merge (identity), normalize_broken
(reorders + reranks), `q'` is in some set of `c_{i+1}`.
-/

/-- The run-containment invariant: `ρ_i ∈ Q_{c_i}` for all `i`.

    Thesis (det:1432–1433): "Let p₀, p₁, … be the sequence of rank-profiles
    such that pᵢ = rp(qᵢ) are the rank profiles of states along the run."

    The containment `qᵢ ∈ Q_{cᵢ}` is the precondition for defining `pᵢ`:
    the profile is the sequence of ranks along the path from root to the
    position of `qᵢ` in the macro-state `cᵢ`.

    *Proof:* by induction on `i`.
    - Base: `ρ₀ ∈ nba.start` (from `acceptingRun_start`), and `c₀` is
      initialized with `nba.start` as its only set, so `Q_{c₀} = nba.start`.
    - Step: `ρ_i ∈ Q_{c_i}` and `Tr(ρ_i, w_i, ρ_{i+1})` → `ρ_{i+1} ∈ Q_{c_{i+1}}`.
      Uses `reducedSucc_union_eq_image` to show `ρ_{i+1}` is in some
      child set after `step`, then prune/normalize_broken preserve membership. -/
private lemma preSliceToComponent_normalize_Q_t_eq
    (ps : PreSlice Q) (hpos : 0 < (normalize ps).length)
    (hne : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).s.Nonempty)
    (hdj : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s) :
    (preSliceToComponent_normalize ps hpos hne hdj).Q_t =
      ⋃ e ∈ normalize ps, (e : PreEntry Q).s := by
  ext q
  simp only [Component.Q_t, Set.mem_iUnion]
  constructor
  · intro ⟨i, hi⟩
    exact ⟨(normalize ps).get i, List.get_mem (normalize ps) i, hi⟩
  · intro ⟨e, he_mem, hq⟩
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he_mem
    refine ⟨⟨i, hi⟩, ?_⟩
    subst hi_eq
    exact hq
theorem run_containment
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∀ i, (acceptingRun nba w haccept) i ∈
        (macroStateSeq nba ms0 w htrans i).comp.Q_t := by
  intro i
  induction i with
  | zero => exact hinit
  | succ i' ih =>
    let ρ := acceptingRun nba w haccept
    let c := macroStateSeq nba ms0 w htrans
    have h_tr := acceptingRun_trans nba w haccept i'
    have h_qt := ih
    have h_img : ρ (i' + 1) ∈ nba.setImage (c i').comp.Q_t (w i') := by
      rw [LTS.mem_setImage]
      exact ⟨ρ i', h_qt, h_tr⟩
    have h_eq : (⋃ j : Fin (c i').comp.arity, reducedSucc nba (c i').comp j (w i'))
              = nba.setImage (c i').comp.Q_t (w i') :=
      reducedSucc_union_eq_image nba (c i').comp (w i')
    rw [← h_eq] at h_img
    simp only [Set.mem_iUnion] at h_img
    obtain ⟨k, hk_reduced⟩ := h_img
    have h_step : ρ (i' + 1) ∈ ⋃ e ∈ step nba (c i').comp (w i'), (e : PreEntry Q).s := by
      have h := step_covers_reducedSucc nba (c i').comp (w i')
      have h_in_A : ρ (i' + 1) ∈
          ⋃ k : Fin (c i').comp.arity, reducedSucc nba (c i').comp k (w i') := by
        simp only [Set.mem_iUnion]
        exact ⟨k, hk_reduced⟩
      exact h h_in_A
    have h_prune : ρ (i' + 1) ∈
        ⋃ e ∈ (prune (step nba (c i').comp (w i'))).slice, (e : PreEntry Q).s :=
      prune_preserves_union (step nba (c i').comp (w i')) h_step
    have h_norm : ρ (i' + 1) ∈
        ⋃ e ∈ normalize (prune (step nba (c i').comp (w i'))).slice, (e : PreEntry Q).s :=
      normalize_preserves_union _ _ h_prune
    have h_succ : macroStateSeq nba ms0 w htrans (i' + 1) =
        macroTransition nba (c i') (w i') (htrans i' (c i')) :=
      macroStateSeq_succ _ _ _ _ _
    rw [h_succ]
    have h_eq_Q_t : (macroTransition nba (c i') (w i') (htrans i' (c i'))).comp.Q_t =
        ⋃ e ∈ normalize (prune (step nba (c i').comp (w i'))).slice,
          (e : PreEntry Q).s := by
      show (preSliceToComponent_normalize
        (prune (step nba (c i').comp (w i'))).slice _ _ _).Q_t =
        ⋃ e ∈ normalize (prune (step nba (c i').comp (w i'))).slice,
          (e : PreEntry Q).s
      rw [preSliceToComponent_normalize_Q_t_eq]
    rw [h_eq_Q_t]
    exact h_norm

/-- **Tree-model `profileAt` (R5):** the rank-profile of the tracked run-state
    at time `n` along the tree-preserving `macroStateSeq`. Uses `rankProfileOf`
    to extract the rank path from root to the tracked state. -/
noncomputable def profileAt
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) : List ℕ :=
  rankProfileOf (macroStateSeq nba ms0 w htrans n).comp
    (acceptingRun nba w haccept n)
    (run_containment nba w haccept ms0 hinit htrans n)

/-- **R9: Profile stabilization for `profileAt` (det:1498-1506).**
    Applies `profile_stabilizes` to the `profileAt` sequence, using `hmono`
    and `hbounded` as hypotheses. After some time `i0`, the k-cut is stable. -/
lemma profileAt_stabilizes
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k bound : ℕ)
    (hmono : ∀ i, profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (profileAt nba w haccept ms0 hinit htrans i))
    (hbounded : ∀ i, (kcut k (profileAt nba w haccept ms0 hinit htrans i)).length ≤ bound ∧
      ∀ r ∈ kcut k (profileAt nba w haccept ms0 hinit htrans i), r ≤ bound + k) :
    ∃ i₀, ∀ i ≥ i₀,
      profileEqk k (profileAt nba w haccept ms0 hinit htrans i)
                  (profileAt nba w haccept ms0 hinit htrans (i + 1)) := by
  exact profile_stabilizes
    (fun n => profileAt nba w haccept ms0 hinit htrans n) k bound hmono hbounded

/-- **hbounded is provable**: the k-cut of `profileAt n` has length ≤ `k + 1`
    (strictly increasing profile → at most k elements < k, plus 1 ≥ k, via
    `rankProfile_strictly_increasing` + `kcut_length_le_of_pairwise_lt`)
    and all elements ≤ `Fintype.card Q` (profile elements < poolSize = arity ≤ |Q|,
    via `rankProfile_elements_lt_poolSize` + `Component.arity_le_card`).
    The plumbing through `idxOf`/`rankProfileOf` is the same pattern as
    `step3_4_combined` (requires `Classical.choose` position tracking).
    Declared with `sorry` until the plumbing is connected. -/
lemma profileAt_hbounded
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) :
    ∃ bound : ℕ, ∀ i, (kcut k (profileAt nba w haccept ms0 hinit htrans i)).length ≤ bound ∧
      ∀ r ∈ kcut k (profileAt nba w haccept ms0 hinit htrans i), r ≤ bound + k := by
  -- For n ≥ 1: poolSize = arity ≤ |Q| (macroTransition sets poolSize = slice.length = arity)
  -- For n = 0: poolSize = ms0.poolSize (might be larger, use as bound)
  -- Length: always ≤ k+1 (strictly increasing profile)
  set card := Fintype.card Q
  set bound := max (k + 1) (max ms0.poolSize card)
  refine ⟨bound, ?_⟩
  intro i
  let c := (macroStateSeq nba ms0 w htrans i).comp
  let pool := (macroStateSeq nba ms0 w htrans i).poolSize
  let ρ := acceptingRun nba w haccept
  have h_rc : ρ i ∈ c.Q_t := run_containment nba w haccept ms0 hinit htrans i
  have h_pos : ∃ pos : Fin c.arity, c.idxOf (ρ i) = some pos ∧ ρ i ∈ c.sets pos := by
    rw [Component.Q_t, Set.mem_iUnion] at h_rc
    obtain ⟨pos, hpos⟩ := h_rc
    refine ⟨pos, ?_, hpos⟩
    have h_ex : ∃ j : Fin c.arity, ρ i ∈ c.sets j := ⟨pos, hpos⟩
    have h_choose_eq : Classical.choose h_ex = pos := by
      apply c.idxOf_unique
      · exact Classical.choose_spec h_ex
      · exact hpos
    rw [Component.idxOf, dif_pos h_ex, h_choose_eq]
  obtain ⟨pos, h_idxOf, h_pos_mem⟩ := h_pos
  have h_profile : profileAt nba w haccept ms0 hinit htrans i = rankProfile c pos := by
    show rankProfileOf c (ρ i) h_rc = rankProfile c pos
    rw [rankProfileOf, h_idxOf]
  -- Element bound
  have h_elem : ∀ r ∈ kcut k (profileAt nba w haccept ms0 hinit htrans i), r ≤ bound + k := by
    intro r hr
    have h_mem : r ∈ rankProfile c pos := by
      rw [← h_profile]; exact kcut_elements_mem r hr
    have h_lt : r < pool := rankProfile_elements_lt_poolSize c pos r h_mem
    -- pool ≤ max ms0.poolSize card: for n=0, pool=ms0.poolSize; for n≥1, pool=arity≤card
    have h_pool_le : pool ≤ max ms0.poolSize card := by
      by_cases hi : i = 0
      · -- n = 0: pool = ms0.poolSize
        show (macroStateSeq nba ms0 w htrans i).poolSize ≤ max ms0.poolSize card
        rw [hi]
        show (macroStateSeq nba ms0 w htrans 0).poolSize ≤ max ms0.poolSize card
        rw [show macroStateSeq nba ms0 w htrans 0 = ms0 from rfl]
        omega
      · -- n ≥ 1: pool = arity ≤ card (from macroTransition construction)
        have : pool = c.arity := by
          obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
          subst hm
          have h_succ : macroStateSeq nba ms0 w htrans (m + 1) =
            macroTransition nba (macroStateSeq nba ms0 w htrans m) (w m)
              (htrans m (macroStateSeq nba ms0 w htrans m)) := macroStateSeq_succ _ _ _ _ _
          show (macroStateSeq nba ms0 w htrans (m + 1)).poolSize =
               (macroStateSeq nba ms0 w htrans (m + 1)).comp.arity
          rw [h_succ]
          rfl
        rw [this]; exact c.arity_le_card.trans (Nat.le_max_right _ _)
    omega
  -- Length bound
  have h_pw := rankProfile_strictly_increasing c pos
  have h_len : (kcut k (profileAt nba w haccept ms0 hinit htrans i)).length ≤ bound := by
    rw [h_profile]; exact (kcut_length_le_of_pairwise_lt h_pw).trans (Nat.le_max_left _ _)
  exact ⟨h_len, h_elem⟩
lemma soundness_conclusion
    (priority : ℕ → ℕ)  -- priority sequence of the DPA run
    (k : ℕ)
    (hgreen_io : ∃ i₀, ∀ i ≥ i₀, priority i ≠ 2 * k → priority i > 2 * k)
    -- After i₀, no priority below 2k appears (no rank < k is active).
    (hgreen : ∀ j, ∃ i ≥ j, priority i = 2 * k) :
    -- Priority 2k appears i.o.
    -- Conclusion: the smallest i.o. priority is even (it's 2k).
    ∃ m, (∀ j, ∃ i ≥ j, priority i = m) ∧ Even m ∧
          ∀ m' < m, ∃ i₀, ∀ i ≥ i₀, priority i ≠ m' := by
  -- m = 2k is i.o. (by hgreen), even (trivially), and no smaller priority
  -- is i.o. (by hgreen_io: after some i₀, all priorities are either 2k or > 2k).
  obtain ⟨i₀, h_no_below⟩ := hgreen_io
  refine ⟨2 * k, hgreen, ⟨k, by omega⟩, ?_⟩
  -- Show: for all m' < 2k, m' is not i.o.
  intro m' hm'
  -- After i₀, priority ≠ m' (since m' < 2k, and after i₀ priority ≥ 2k).
  refine ⟨i₀, fun i hi => ?_⟩
  have h := h_no_below i hi
  by_contra heq
  -- heq : priority i = m'
  -- m' < 2k, so priority i < 2k
  have hne : priority i ≠ 2 * k := by omega
  -- h hne : priority i > 2 * k
  have := h hne
  omega

/-- **C1 (tree-model):** accepting run visits left children infinitely often.
    Same as `accepting_run_visits_leftChild_inf` but using `macroStateSeq` and
    `run_containment` (tree-preserving normalize). -/
lemma accepting_run_visits_leftChild_inf_tree
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∃ᶠ i in Filter.atTop,
      ∃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
        (acceptingRun nba w haccept) (i + 1) ∈
          leftChild nba (macroStateSeq nba ms0 w htrans i).comp j (w i) := by
  let ρ := acceptingRun nba w haccept
  let c := macroStateSeq nba ms0 w htrans
  have h_inf_accept := acceptingRun_inf_accept nba w haccept
  have h_inf_accept_succ : ∃ᶠ i in Filter.atTop, ρ (i + 1) ∈ nba.accept := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk_ge, hk_acc⟩ := (Filter.frequently_atTop.mp h_inf_accept) (N + 1)
    refine ⟨k - 1, ?_, ?_⟩
    · omega
    · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      rw [hk1]; exact hk_acc
  have h_rc := run_containment nba w haccept ms0 hinit htrans
  refine h_inf_accept_succ.mono ?_
  intro i hi_accept
  have h_tr := acceptingRun_trans nba w haccept i
  have h_img : ρ (i + 1) ∈ nba.setImage (c i).comp.Q_t (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rc i, h_tr⟩
  exact accepting_successor_in_some_leftChild nba (c i).comp (w i)
    (ρ (i + 1)) hi_accept h_img

/-- Helper for `step3_4_combined`: if `e_surv.r ≥ k` and `hfrozen` holds, then
    the run-state's position in `c_{j+1}` has rank `≥ k`, giving
    `kcutLast k (profileAt (j+1)) ≥ k`, contradicting constancy. -/
private lemma step3_4_r_ge_k_contradiction
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol) (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q) (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i₀ j : ℕ) (hj_i₀ : i₀ ≤ j) (i : ℕ) (hi_ge : i₀ ≤ i) (hij : i ≤ j)
    (hfrozen : ∀ i ≥ i₀, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice))
    (h_const : ∀ j' ≥ i,
      profileAt nba w haccept ms0 hinit htrans j' =
      profileAt nba w haccept ms0 hinit htrans i)
    (h_lt : kcutLast k (profileAt nba w haccept ms0 hinit htrans i) < k)
    (prune_j : PruneResult Q)
    (e_surv : PreEntry Q) (h_surv_mem : e_surv ∈ prune_j.slice)
    (h_rho_in_es : (acceptingRun nba w haccept) (j + 1) ∈ e_surv.s)
    (h_er_ge_k : k ≤ e_surv.r)
    (h_prune_eq : prune_j = prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))) :
    False := by
  subst h_prune_eq
  -- Now prune_j is replaced by prune (step ...) everywhere; types match by defeq
  obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp h_surv_mem
  have hidx_norm : idx < (normalize (prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice).length := by
    rw [normalize_length]; exact hidx_len
  have hfrozen_j : k ≤ ((prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice.filter (fun e => e.r < k)).length :=
    hfrozen j hj_i₀
  have h_er_ge_k' : k ≤ ((prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice[idx]'hidx_len).r := by
    rw [hidx_eq]; exact h_er_ge_k
  have h_dense_ge : k ≤ ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice)[idx]'hidx_norm).r :=
    normalize_dense_rank_ge_of_frozen _ k idx hidx_len h_er_ge_k' hfrozen_j
  -- After subst, (macroStateSeq (j+1)).comp.arity = (normalize (prune (step ...)).slice).length by defeq
  have h_rank_ge : k ≤ ((macroStateSeq nba ms0 w htrans (j + 1)).comp.rank
      ⟨idx, hidx_norm⟩ : ℕ) := by
    have h : ((macroStateSeq nba ms0 w htrans (j + 1)).comp.rank ⟨idx, hidx_norm⟩ : ℕ) =
        ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice).get
          ⟨idx, hidx_norm⟩).r := rfl
    rw [h, List.get_eq_getElem]; exact h_dense_ge
  have h_sets : (macroStateSeq nba ms0 w htrans (j + 1)).comp.sets
      ⟨idx, hidx_norm⟩ = e_surv.s := by
    have h1 : (macroStateSeq nba ms0 w htrans (j + 1)).comp.sets ⟨idx, hidx_norm⟩ =
        (List.get (normalize (prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice)
          ⟨idx, hidx_norm⟩).s := rfl
    rw [h1, List.get_eq_getElem]
    have h2 := normalize_get_s _ idx hidx_len
    rw [h2, hidx_eq]
  let ρ := acceptingRun nba w haccept
  have h_rc := run_containment nba w haccept ms0 hinit htrans (j + 1)
  have h_rho_in_sets : ρ (j + 1) ∈
      (macroStateSeq nba ms0 w htrans (j + 1)).comp.sets ⟨idx, hidx_norm⟩ := by
    rw [h_sets]; exact h_rho_in_es
  have h_idxOf : (macroStateSeq nba ms0 w htrans (j + 1)).comp.idxOf
      (ρ (j + 1)) = some ⟨idx, hidx_norm⟩ := by
    have h_ex : ∃ i, ρ (j + 1) ∈
        (macroStateSeq nba ms0 w htrans (j + 1)).comp.sets i :=
      ⟨⟨idx, hidx_norm⟩, h_rho_in_sets⟩
    have h_choose_eq : Classical.choose h_ex = ⟨idx, hidx_norm⟩ := by
      apply (macroStateSeq nba ms0 w htrans (j + 1)).comp.idxOf_unique
      · exact Classical.choose_spec h_ex
      · exact h_rho_in_sets
    rw [Component.idxOf, dif_pos h_ex, h_choose_eq]
  have h_profile : profileAt nba w haccept ms0 hinit htrans (j + 1) =
      rankProfile (macroStateSeq nba ms0 w htrans (j + 1)).comp ⟨idx, hidx_norm⟩ := by
    show rankProfileOf (macroStateSeq nba ms0 w htrans (j + 1)).comp
        (ρ (j + 1)) h_rc = _
    rw [rankProfileOf, h_idxOf]
  have h_kcutLast_ge : k ≤ kcutLast k (profileAt nba w haccept ms0 hinit htrans (j + 1)) := by
    rw [h_profile]
    exact rankProfile_kcutLast_ge_of_rank_ge ⟨idx, hidx_norm⟩ h_rank_ge
  have h_const_j1 := h_const (j + 1) (by omega : i ≤ j + 1)
  rw [h_const_j1] at h_kcutLast_ge
  exact absurd h_kcutLast_ge (Nat.not_le_of_lt h_lt)

/-- **Step 3+4 combined (tree-model): after stabilization, mᵢ ≥ k (det:1508–1532).**

    Tree-preserving version: uses `profileAt` (multi-element profiles) and
    `normalize` (order-preserving rerank). Takes `hmono` (step monotonicity)
    as a hypothesis.

    *Proof:* Assume `kcutLast k (profileAt i) < k`. By `kcut_eq_self_of_kcutLast_lt`
    + `profile_eq_of_profileEqk_of_kcutLast_lt` + stability: profile is constant.
    C1 gives a left-child visit at `j ≥ i`. The left child's fresh rank `≥ k`.
    After normalize (dense rank), the component's rank at the run-state's position
    is `≥ k` (from `normalize_dense_rank_ge_of_frozen` + `hfrozen`).
    By `rankProfile_kcutLast_ge_of_rank_ge`: `kcutLast k (profileAt (j+1)) ≥ k`,
    contradicting constancy. The `r < k` sub-cases use the green/domRank argument. -/
lemma step3_4_combined
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i₀ : ℕ)
    (hstable : ∀ i ≥ i₀,
      profileEqk k (profileAt nba w haccept ms0 hinit htrans i)
                  (profileAt nba w haccept ms0 hinit htrans (i + 1)))
    (hmono : ∀ i ≥ i₀,
      profileLEk k (profileAt nba w haccept ms0 hinit htrans (i + 1))
                   (profileAt nba w haccept ms0 hinit htrans i))
    (hi₀_pos : 1 ≤ i₀)
    (hdomrank_ge_k : ∀ i ≥ i₀,
      k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank)
    (hpool_ge_k : ∀ i ≥ i₀,
      k ≤ (macroStateSeq nba ms0 w htrans i).poolSize)
    (hfrozen : ∀ i ≥ i₀, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice)) :
    ∀ i ≥ i₀, k ≤ kcutLast k (profileAt nba w haccept ms0 hinit htrans i) := by
  -- C1: accepting run visits left children infinitely often.
  have h_c1 := accepting_run_visits_leftChild_inf_tree nba w haccept ms0 hinit htrans
  intro i hi_ge
  by_contra hcontra
  have h_lt : kcutLast k (profileAt nba w haccept ms0 hinit htrans i) < k := by omega
  -- Constancy: profileAt j = profileAt i for all j ≥ i
  -- (stability + kcutLast < k → profile_eq_of_profileEqk_of_kcutLast_lt)
  have h_const : ∀ j ≥ i,
      profileAt nba w haccept ms0 hinit htrans j =
      profileAt nba w haccept ms0 hinit htrans i := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'_i₀ : i₀ ≤ j' := Nat.le_trans hi_ge hj'
      have hstab := hstable j' hj'_i₀
      have h_lt_j' : kcutLast k (profileAt nba w haccept ms0 hinit htrans j') < k :=
        ih.symm ▸ h_lt
      have := profile_eq_of_profileEqk_of_kcutLast_lt hstab h_lt_j'
      rw [← this, ih]
  -- C1: get a left-child visit at j ≥ i
  have h_visits_inf : ∃ᶠ j in Filter.atTop, j ≥ i ∧
      ∃ m : Fin (macroStateSeq nba ms0 w htrans j).comp.arity,
        (acceptingRun nba w haccept) (j + 1) ∈
          leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j) := by
    have := h_c1
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j, hj_ge, hj_visit⟩ := (Filter.frequently_atTop.mp this) (max N i)
    exact ⟨j, by omega, (by omega : i ≤ j), hj_visit⟩
  obtain ⟨j, hj_ge_i, hj_ge_N, hj_visit⟩ :=
    (Filter.frequently_atTop.mp h_visits_inf) i
  obtain ⟨m, hm⟩ := hj_visit
  let step_j := step nba (macroStateSeq nba ms0 w htrans j).comp (w j)
  let prune_j := prune step_j
  have hj_i₀ : i₀ ≤ j := Nat.le_trans hi_ge hj_ge_i
  have h_leftChild_nonempty : (leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j)).Nonempty :=
    ⟨(acceptingRun nba w haccept) (j + 1), hm⟩
  have h_step_mem : ⟨leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j),
                     (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ)⟩ ∈ step_j :=
    leftChild_rank_is_fresh nba (macroStateSeq nba ms0 w htrans j).comp m (w j)
  have h_survives : ∃ e' ∈ prune_j.slice,
      e'.s = leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j) :=
    nonempty_entry_survives_prune step_j
      ⟨leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j),
       (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ)⟩
      h_step_mem h_leftChild_nonempty
  obtain ⟨e_surv, h_surv_mem, h_surv_s⟩ := h_survives
  have h_r_in_slice : e_surv.r ∈ prune_j.slice.map (·.r) := by
    simp only [List.mem_map, exists_prop]
    exact ⟨e_surv, h_surv_mem, rfl⟩
  have h_rho_in_es : (acceptingRun nba w haccept) (j + 1) ∈ e_surv.s := by
    rw [h_surv_s]; exact hm
  have h_tracking := consolidated_rank_tracking step_j e_surv.r h_r_in_slice
  rcases h_tracking with h_in_empty | h_from_nonempty
  · -- Case A: r ∈ ranksAtEmpty
    have h_green : e_surv.r ∈ prune_j.green :=
      (green_iff_in_slice_and_ranksAtEmpty step_j e_surv.r).mpr ⟨h_r_in_slice, h_in_empty⟩
    by_cases hrk : e_surv.r < k
    · -- r < k and green → domRank ≤ r < k, contradicting domRank ≥ k
      have hdom := domRank_le_of_green step_j e_surv.r h_green
      have hk := hdomrank_ge_k j hj_i₀
      have hk' : k ≤ (prune step_j).domRank := hk
      omega
    · -- r ≥ k: dense rank ≥ k → kcutLast ≥ k → contradiction with constancy
      exact step3_4_r_ge_k_contradiction nba w haccept ms0 hinit htrans k i₀ j hj_i₀ i hi_ge
        hj_ge_i hfrozen h_const h_lt prune_j e_surv h_surv_mem h_rho_in_es (by omega) rfl
  · -- Case B: ∃ non-empty entry with rank r
    by_cases hrk : e_surv.r < k
    · -- r < k: consolidated → ranksAtEmpty → green → domRank ≤ r < k → contradiction
      have hpool := hpool_ge_k j hj_i₀
      have h_lt_orig : e_surv.r ≠ (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ) := by omega
      have hunique : ∀ e' ∈ step_j,
          e'.s = leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j) →
          e'.r = (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ) := by
        intro e' he' hs'
        have h_mem : e' ∈ step nba (macroStateSeq nba ms0 w htrans j).comp (w j) := he'
        simp only [step, List.mem_flatMap] at h_mem
        obtain ⟨n, hn_mem, hn_in⟩ := h_mem
        have hn_val : n < (macroStateSeq nba ms0 w htrans j).comp.arity := List.mem_range.mp hn_mem
        rw [dif_pos hn_val] at hn_in
        simp only [List.mem_cons, List.mem_singleton] at hn_in
        rcases hn_in with heq1 | heq2
        · let n_fin : Fin (macroStateSeq nba ms0 w htrans j).comp.arity := ⟨n, hn_val⟩
          have hs_eq : leftChild nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j) =
              leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j) := by
            have : e'.s = _ := hs'; rw [heq1] at this; exact this
          by_cases hnm : (n : ℕ) = (m : ℕ)
          · have : e'.r = (macroStateSeq nba ms0 w htrans j).poolSize + n := by rw [heq1]
            omega
          · exfalso
            have hne : n_fin ≠ m := by
              intro h; apply hnm; have := Fin.val_inj.mpr h; exact this
            have h_disj : Disjoint
                (leftChild nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j))
                (leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j)) := by
              have hrs : Disjoint
                  (reducedSucc nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j))
                  (reducedSucc nba (macroStateSeq nba ms0 w htrans j).comp m (w j)) :=
                reducedSucc_disjoint nba (macroStateSeq nba ms0 w htrans j).comp n_fin m (w j) hne
              exact Set.disjoint_of_subset
                (@Set.inter_subset_left _ (reducedSucc nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j)) nba.accept)
                (@Set.inter_subset_left _ (reducedSucc nba (macroStateSeq nba ms0 w htrans j).comp m (w j)) nba.accept)
                hrs
            have h_nonempty : (leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j)).Nonempty :=
              h_leftChild_nonempty
            rw [← hs_eq] at h_nonempty
            exact absurd h_nonempty (by
              have h_inter : (leftChild nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j)) ∩
                     (leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j)) = ∅ :=
                Set.disjoint_iff_inter_eq_empty.mp h_disj
              rw [← hs_eq, Set.inter_self] at h_inter
              exact (Set.not_nonempty_iff_eq_empty.mpr h_inter))
        · rcases heq2 with heq2' | hempty
          · exfalso
            have h_rc_subset : e'.s ⊆ (nba.accept : Set Q)ᶜ := by
              rw [heq2']; intro q hq; exact hq.2
            have h_lc_subset : e'.s ⊆ (nba.accept : Set Q) := by
              rw [hs']; intro q hq; exact hq.2
            have h_ne : e'.s.Nonempty := by rw [hs']; exact h_leftChild_nonempty
            obtain ⟨q, hq⟩ := h_ne
            exact absurd (h_lc_subset hq) (h_rc_subset hq)
          · exact absurd hempty (by simp)
      have h_in_empty := consolidated_lt_original_in_ranksAtEmpty step_j
        ⟨leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j),
         (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ)⟩
        h_step_mem h_leftChild_nonempty hunique e_surv.r
        ⟨e_surv, h_surv_mem, h_surv_s, rfl⟩ h_lt_orig
      have h_green : e_surv.r ∈ prune_j.green :=
        (green_iff_in_slice_and_ranksAtEmpty step_j e_surv.r).mpr ⟨h_r_in_slice, h_in_empty⟩
      have hdom := domRank_le_of_green step_j e_surv.r h_green
      have hk := hdomrank_ge_k j hj_i₀
      have hk' : k ≤ (prune step_j).domRank := hk
      omega
    · -- r ≥ k: same dense rank argument
      exact step3_4_r_ge_k_contradiction nba w haccept ms0 hinit htrans k i₀ j hj_i₀ i hi_ge
        hj_ge_i hfrozen h_const h_lt prune_j e_surv h_surv_mem h_rho_in_es (by omega) rfl

/-! ## hmono: cross-step profile monotonicity (det:1454–1496) -/

/-- `kcut k (l ++ [x])` = `l ++ [x]` when `l` has no element `≥ k`
    (`l.dropWhile (· < k) = []`), and = `kcut k l` when `l` has an element
    `≥ k` (the cut is determined by `l` alone, since the `≥k` element already
    occurs in `l` and `takeWhile`/`dropWhile` stop there). -/
lemma kcut_append_singleton {k : ℕ} {l : List ℕ} {x : ℕ} :
    kcut k (l ++ [x]) = if l.dropWhile (· < k) = [] then l ++ [x] else kcut k l := by
  by_cases h_drop : l.dropWhile (· < k) = []
  · rw [if_pos h_drop]
    have h_all := List.dropWhile_eq_nil_iff.mp h_drop
    have h_take_l : l.takeWhile (· < k) = l := List.takeWhile_eq_self_iff.mpr h_all
    have h_take_app : (l ++ [x]).takeWhile (· < k) = l ++ [x].takeWhile (· < k) :=
      List.takeWhile_append_of_pos h_all
    have h_drop_app : (l ++ [x]).dropWhile (· < k) = [x].dropWhile (· < k) :=
      List.dropWhile_append_of_pos h_all
    show kcut k (l ++ [x]) = l ++ [x]
    unfold kcut
    rw [h_take_app, h_drop_app]
    by_cases hxk : decide (x < k) = true
    · have hxd : [x].dropWhile (· < k) = [] := by
        rw [List.dropWhile_cons, if_pos hxk, List.dropWhile_nil]
      have hxt : [x].takeWhile (· < k) = [x] := by
        rw [List.takeWhile_cons, if_pos hxk, List.takeWhile_nil]
      rw [hxd, hxt]; simp
    · have hxd : [x].dropWhile (· < k) = [x] := by
        rw [List.dropWhile_cons, if_neg hxk]
      have hxt : [x].takeWhile (· < k) = [] := by
        rw [List.takeWhile_cons, if_neg hxk]
      rw [hxd, hxt]; simp
  · rw [if_neg h_drop]
    have h_p_eq : l.takeWhile (· < k) ++ l.dropWhile (· < k) = l := by simp
    have h_tw_neg : ¬ (l.takeWhile (· < k)).length = l.length := by
      intro h
      have h_sum : (l.takeWhile (· < k)).length + (l.dropWhile (· < k)).length = l.length := by
        rw [← List.length_append, h_p_eq]
      rw [h] at h_sum
      have h_dw : (l.dropWhile (· < k)).length = 0 := by omega
      exact h_drop (List.length_eq_zero_iff.mp h_dw)
    have h_take_app : (l ++ [x]).takeWhile (· < k) = l.takeWhile (· < k) := by
      rw [List.takeWhile_append, if_neg h_tw_neg]
    have h_drop_app : (l ++ [x]).dropWhile (· < k) = l.dropWhile (· < k) ++ [x] := by
      rw [List.dropWhile_append]
      cases h : l.dropWhile (· < k) with
      | nil => exact absurd h h_drop
      | cons hd tl => simp [h]
    show kcut k (l ++ [x]) = kcut k l
    unfold kcut
    rw [h_take_app, h_drop_app]
    cases h : l.dropWhile (· < k) with
    | nil => exact absurd h h_drop
    | cons hd tl => simp [h]

lemma kcut_append_singleton_pos {k : ℕ} {l : List ℕ} {x : ℕ}
    (h : l.dropWhile (· < k) = []) : kcut k (l ++ [x]) = l ++ [x] := by
  rw [kcut_append_singleton, if_pos h]

lemma kcut_append_singleton_neg {k : ℕ} {l : List ℕ} {x : ℕ}
    (h : l.dropWhile (· < k) ≠ []) : kcut k (l ++ [x]) = kcut k l := by
  rw [kcut_append_singleton, if_neg h]

/-- `kcut k l = l` iff `l.dropWhile (· < k) = []` (all `< k`) or
    `l.dropWhile (· < k) = [h]` (a single `≥ k` element at the end). -/
lemma kcut_eq_self_iff {k : ℕ} {l : List ℕ} :
    kcut k l = l ↔
      l.dropWhile (· < k) = [] ∨
      ∃ h, l.dropWhile (· < k) = [h] := by
  constructor
  · intro heq
    by_cases h_drop : l.dropWhile (· < k) = []
    · exact Or.inl h_drop
    · right
      obtain ⟨hd, tl, h_drop_cons⟩ := List.exists_cons_of_ne_nil h_drop
      have h_split : l.takeWhile (· < k) ++ l.dropWhile (· < k) = l := by simp
      have h_kcut : kcut k l = l.takeWhile (· < k) ++ [hd] := by
        unfold kcut; rw [h_drop_cons]
      rw [h_drop_cons] at h_split
      rw [h_kcut] at heq
      -- heq: l.takeWhile (·<k) ++ [hd] = l; h_split: l.takeWhile (·<k) ++ hd :: tl = l
      have h_eq : l.takeWhile (· < k) ++ [hd] = l.takeWhile (· < k) ++ hd :: tl :=
        heq.trans h_split.symm
      have h_tl_nil : tl = [] := by
        have h_len : (l.takeWhile (· < k) ++ [hd]).length =
                     (l.takeWhile (· < k) ++ hd :: tl).length := by rw [h_eq]
        simp only [List.length_append, List.length_cons, List.length_nil] at h_len
        have : tl.length = 0 := by omega
        exact List.length_eq_zero_iff.mp this
      refine ⟨hd, ?_⟩
      rw [h_drop_cons, h_tl_nil]
  · rintro (h | ⟨h, hd_drop⟩)
    · -- all < k
      have h_all := List.dropWhile_eq_nil_iff.mp h
      have h_take : l.takeWhile (· < k) = l := List.takeWhile_eq_self_iff.mpr h_all
      unfold kcut; rw [h, h_take]; simp
    · unfold kcut; rw [hd_drop]
      have h_split : l.takeWhile (· < k) ++ l.dropWhile (· < k) = l := by simp
      rw [hd_drop] at h_split
      exact h_split

/-- If `l.dropWhile (· < k) = h :: _` then `¬ (h < k)` (head of dropWhile
    fails the predicate). -/
lemma dropWhile_head_ge {k : ℕ} {l : List ℕ} {h : ℕ} {tl : List ℕ}
    (h_drop : l.dropWhile (· < k) = h :: tl) : ¬ (h < k) :=
  head_dropWhile_not_lt h_drop

lemma profileLT_snoc_of_ascending (A B : List ℕ) (an bo : ℕ)
    (hLT : profileLT A B)
    (hA : ∀ a ∈ A, a ≤ an) (hB : ∀ b ∈ B, b ≤ bo) (hle : an ≤ bo) :
    profileLT (A ++ [an]) (B ++ [bo]) := by
  -- m' = min (A.length+1) (B.length+1) = min A.length B.length + 1
  have h_m_eq : min (A ++ [an]).length (B ++ [bo]).length = min A.length B.length + 1 := by
    simp only [List.length_append, List.length_singleton, Nat.add_min_add_right]
  have h_take_A_full : (A ++ [an]).take (A.length + 1) = A ++ [an] :=
    List.take_of_length_le (by simp [List.length_append])
  have h_take_B_full : (B ++ [bo]).take (B.length + 1) = B ++ [bo] :=
    List.take_of_length_le (by simp [List.length_append])
  -- Helper: take (i+1) l = take i l ++ [l.get ⟨i, h⟩] (when i < l.length)
  have h_take_A_len : A.take A.length = A := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
  have h_take_B_len : B.take B.length = B := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
  unfold profileLT at hLT
  rcases Nat.lt_trichotomy A.length B.length with hlt | heq_len | hgt
  · -- A.length < B.length: m = A.length, profileLT A B must be lex (A.take A.length = A < B.take A.length)
    rw [min_eq_left (Nat.le_of_lt hlt)] at hLT
    rcases hLT with hlex | ⟨heq, hgt2⟩
    · -- hlex : A < B.take A.length (lex)
      unfold profileLT
      rw [h_m_eq, min_eq_left (by omega)]
      left
      rw [h_take_A_full]
      have h_take_B : (B ++ [bo]).take (A.length + 1) = B.take (A.length + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      rw [h_take_B]
      -- B.take (A.length+1) = B.take A.length ++ [B.get ⟨A.length, hlt⟩]
      have h_B_split : B.take (A.length + 1) = B.take A.length ++ [B[A.length]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      rw [h_B_split]
      have hlex_lex : List.Lex (· < ·) A (B.take A.length) := by
        have : A.take A.length < B.take A.length := hlex
        rw [h_take_A_len] at this; exact (List.lt_iff_lex_lt _ _).mp this
      have hlen_eq : A.length = (B.take A.length).length := by simp [List.length_take, min_eq_left (Nat.le_of_lt hlt)]
      -- B[A.length] = B.get ⟨A.length, hlt⟩; use the [] form consistently
      have h_B_get : B[A.length] = B.get ⟨A.length, hlt⟩ := rfl
      rw [h_B_get]
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_both hlex_lex hlen_eq _ _)
    · exfalso; omega
  · -- A.length = B.length: m = A.length, profileLT A B must be lex (A < B)
    rw [heq_len, min_self] at hLT
    rcases hLT with hlex | ⟨heq, hgt2⟩
    · unfold profileLT
      rw [h_m_eq, ← heq_len, min_self]
      left
      rw [h_take_A_full]
      have h_take_B_eq : (B ++ [bo]).take (A.length + 1) = B ++ [bo] := by
        rw [heq_len]; exact h_take_B_full
      rw [h_take_B_eq]
      have hlex_lex : List.Lex (· < ·) A B := by
        have hlex' : A < B := by
          have hAA : A.take B.length = A := by rw [← heq_len]; exact h_take_A_len
          have hBB : B.take B.length = B := h_take_B_len
          have := hlex; rw [hAA, hBB] at this; exact this
        exact (List.lt_iff_lex_lt _ _).mp hlex'
      have hlen_eq : A.length = B.length := heq_len
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_both hlex_lex hlen_eq _ _)
    · exfalso; omega
  · -- A.length > B.length: m = B.length, profileLT A B: lex OR equal-prefix+longer
    rw [min_eq_right (Nat.le_of_lt hgt)] at hLT
    rcases hLT with hlex | ⟨heq, hgt2⟩
    · -- hlex : A.take B.length < B (lex)
      unfold profileLT
      rw [h_m_eq, min_eq_right (by omega)]
      left
      have h_take_A : (A ++ [an]).take (B.length + 1) = A.take (B.length + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      have h_A_split : A.take (B.length + 1) = A.take B.length ++ [A[B.length]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hgt, Option.toList_some]
      rw [h_take_A, h_A_split, h_take_B_full]
      have hlex_lex : List.Lex (· < ·) (A.take B.length) B := by
        have : A.take B.length < B.take B.length := hlex
        rw [h_take_B_len] at this; exact (List.lt_iff_lex_lt _ _).mp this
      have hlen_eq : (A.take B.length).length = B.length := by
        rw [List.length_take, min_eq_left (Nat.le_of_lt hgt)]
      have h_A_get : A[B.length] = A.get ⟨B.length, hgt⟩ := rfl
      rw [h_A_get]
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_both hlex_lex hlen_eq _ _)
    · -- heq : A.take B.length = B, hgt2 : A.length > B.length
      -- (A++[an]).take (B.length+1) = A.take B.length ++ [A.get B.length] = B ++ [A.get B.length]
      -- (B++[bo]).take (B.length+1) = B ++ [bo]
      -- A.get B.length ∈ A, so ≤ an ≤ bo.
      have h_A_get : A[B.length] ≤ bo := by
        have h_mem : A.get ⟨B.length, hgt⟩ ∈ A := A.get_mem ⟨B.length, hgt⟩
        have h_le_an : A.get ⟨B.length, hgt⟩ ≤ an := hA _ h_mem
        have h_eq : A[B.length] = A.get ⟨B.length, hgt⟩ := rfl
        rw [h_eq]; omega
      unfold profileLT
      rw [h_m_eq, min_eq_right (Nat.le_of_lt hgt)]
      show List.take (B.length + 1) (A ++ [an]) < List.take (B.length + 1) (B ++ [bo]) ∨
           (List.take (B.length + 1) (A ++ [an]) = List.take (B.length + 1) (B ++ [bo]) ∧
            (A ++ [an]).length > (B ++ [bo]).length)
      have h_take_A : (A ++ [an]).take (B.length + 1) = A.take (B.length + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      have h_A_split : A.take (B.length + 1) = A.take B.length ++ [A[B.length]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hgt, Option.toList_some]
      rw [h_take_A, h_A_split, heq, h_take_B_len, h_take_B_full]
      have h_A_get_eq : A[B.length] = A.get ⟨B.length, hgt⟩ := rfl
      rw [h_A_get_eq]
      have h_A_get_le : A.get ⟨B.length, hgt⟩ ≤ bo := by rw [← h_A_get_eq]; exact h_A_get
      rcases Nat.lt_or_eq_of_le h_A_get_le with hlt_ab | heq_ab
      · left
        exact (List.lt_iff_lex_lt _ _).mpr (lex_append_last B hlt_ab)
      · right
        constructor
        · rw [heq_ab]
        · simp only [List.length_append, List.length_singleton]; omega

lemma profileLT_append_right_of_lex {A B : List ℕ} (h : profileLT A B)
    (hlex : ∃ t < min A.length B.length, A.take (t+1) < B.take (t+1)) :
    profileLT A (B ++ [bo]) := by
  obtain ⟨t, ht_min, ht_lex⟩ := hlex
  have ht_A : t < A.length := ht_min.trans_le (Nat.min_le_left _ _)
  have ht_B : t < B.length := ht_min.trans_le (Nat.min_le_right _ _)
  have h_take_B_bo : (B ++ [bo]).take (t + 1) = B.take (t + 1) :=
    List.take_append_of_le_length (by omega)
  have hlex_lex : List.Lex (· < ·) (A.take (t + 1)) ((B ++ [bo]).take (t + 1)) := by
    rw [h_take_B_bo]; exact (List.lt_iff_lex_lt _ _).mp ht_lex
  have hlen_eq : (A.take (t + 1)).length = ((B ++ [bo]).take (t + 1)).length := by
    rw [h_take_B_bo]
    simp only [List.length_take]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  have h_A_split : A = A.take (t + 1) ++ A.drop (t + 1) := (List.take_append_drop _ _).symm
  have h_B_split : B ++ [bo] = (B ++ [bo]).take (t + 1) ++ (B ++ [bo]).drop (t + 1) :=
    (List.take_append_drop _ _).symm
  -- profileLT A (B++[bo]): lex case. The lex-decrease is at t < t+1 ≤ min A.length (B++[bo]).length.
  unfold profileLT
  left
  have h_m_le : t + 1 ≤ min A.length (B ++ [bo]).length := by
    simp only [List.length_append, List.length_singleton]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  let m := min A.length (B ++ [bo]).length
  have h_take_m_A : A.take m =
      A.take (t + 1) ++ (A.drop (t + 1)).take (m - (t + 1)) := by
    have h_tw_len : (A.take (t + 1)).length = t + 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    conv_lhs => rw [h_A_split]
    rw [List.take_append, h_tw_len, (List.take_eq_self_iff _).mpr (by rw [h_tw_len]; exact h_m_le)]
  have h_take_m_B : (B ++ [bo]).take m =
      (B ++ [bo]).take (t + 1) ++ ((B ++ [bo]).drop (t + 1)).take (m - (t + 1)) := by
    have h_tw_len : ((B ++ [bo]).take (t + 1)).length = t + 1 := by
      rw [List.length_take, List.length_append, List.length_singleton, Nat.min_eq_left (by omega)]
    conv_lhs => rw [h_B_split]
    rw [List.take_append, h_tw_len, (List.take_eq_self_iff _).mpr (by rw [h_tw_len]; exact h_m_le)]
  rw [h_take_m_A, h_take_m_B]
  exact (List.lt_iff_lex_lt _ _).mpr
    (List.Lex.append_both hlex_lex hlen_eq _ _)

/-- If `List.Lex (· < ·) (a.take m) (b.take m)` with `m ≤ a.length, b.length`,
    then there exists `t < m` with `a.take (t+1) < b.take (t+1)`. -/
private lemma lex_take_exists_pos {a b : List ℕ} {m : ℕ}
    (hm : m ≤ a.length) (hm' : m ≤ b.length)
    (hlex : List.Lex (· < ·) (a.take m) (b.take m)) :
    ∃ t < m, a.take (t + 1) < b.take (t + 1) := by
  induction m generalizing a b with
  | zero => exact absurd hlex (by simp [List.Lex])
  | succ n ih =>
    have h_a_pos : 0 < a.length := by omega
    have h_b_pos : 0 < b.length := by omega
    obtain ⟨hd_a, tl_a, rfl⟩ : ∃ hd tl, a = hd :: tl := by
      match a with
      | [] => simp at h_a_pos
      | h :: t => exact ⟨h, t, rfl⟩
    obtain ⟨hd_b, tl_b, rfl⟩ : ∃ hd tl, b = hd :: tl := by
      match b with
      | [] => simp at h_b_pos
      | h :: t => exact ⟨h, t, rfl⟩
    -- After subst, hm : n + 1 ≤ (hd_a :: tl_a).length, etc.
    have h_take_a : (hd_a :: tl_a).take (n + 1) = hd_a :: tl_a.take n := List.take_succ_cons
    have h_take_b : (hd_b :: tl_b).take (n + 1) = hd_b :: tl_b.take n := List.take_succ_cons
    rw [h_take_a, h_take_b] at hlex
    by_cases h_head : hd_a < hd_b
    · refine ⟨0, by omega, ?_⟩
      have ha1 : (hd_a :: tl_a).take 1 = [hd_a] := by rw [List.take_succ_cons, List.take_zero]
      have hb1 : (hd_b :: tl_b).take 1 = [hd_b] := by rw [List.take_succ_cons, List.take_zero]
      rw [ha1, hb1]
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel h_head)
    · have h_tl_a_len : n ≤ tl_a.length := by
        have h_len : (hd_a :: tl_a).length = tl_a.length + 1 := by simp
        omega
      have h_tl_b_len : n ≤ tl_b.length := by
        have h_len : (hd_b :: tl_b).length = tl_b.length + 1 := by simp
        omega
      cases hlex with
      | rel hrel => exact absurd hrel h_head
      | cons htail =>
        obtain ⟨t, ht, htlex⟩ := ih h_tl_a_len h_tl_b_len htail
        refine ⟨t + 1, by omega, ?_⟩
        have ha2 : (hd_a :: tl_a).take (t + 1 + 1) = hd_a :: tl_a.take (t + 1) :=
          List.take_succ_cons
        have hb2 : (hd_a :: tl_b).take (t + 1 + 1) = hd_a :: tl_b.take (t + 1) :=
          List.take_succ_cons
        rw [Nat.add_assoc, ha2, hb2]
        exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp htlex))

/-- **Snoc-ascending profileLEk:** if `profileLEk k A B`, all elements of `A`
    are `≤ an`, all elements of `B` are `≤ bo`, and `an ≤ bo`, then
    `profileLEk k (A ++ [an]) (B ++ [bo])`. -/
lemma profileLEk_snoc_of_ascending (k : ℕ) (A B : List ℕ) (an bo : ℕ)
    (hAB : profileLEk k A B)
    (hA : ∀ a ∈ A, a ≤ an) (hB : ∀ b ∈ B, b ≤ bo) (hle : an ≤ bo) :
    profileLEk k (A ++ [an]) (B ++ [bo]) := by
  unfold profileLEk at hAB
  show profileLT (kcut k (A ++ [an])) (kcut k (B ++ [bo])) ∨
       kcut k (A ++ [an]) = kcut k (B ++ [bo])
  by_cases hA_drop : A.dropWhile (· < k) = []
  · rw [kcut_append_singleton_pos hA_drop]
    by_cases hB_drop : B.dropWhile (· < k) = []
    · rw [kcut_append_singleton_pos hB_drop]
      rw [show kcut k A = A from (kcut_eq_self_iff.mpr (Or.inl hA_drop))] at hAB
      rw [show kcut k B = B from (kcut_eq_self_iff.mpr (Or.inl hB_drop))] at hAB
      rcases hAB with hLT | hEQ
      · left; exact profileLT_snoc_of_ascending A B an bo hLT hA hB hle
      · by_cases heq_ab : an = bo
        · right; rw [heq_ab]; exact congrArg (· ++ [bo]) hEQ
        · left
          have hlt_ab : an < bo := by omega
          rw [← hEQ]
          exact profileLT_append_last hlt_ab
    · rw [kcut_append_singleton_neg hB_drop]
      rw [show kcut k A = A from (kcut_eq_self_iff.mpr (Or.inl hA_drop))] at hAB
      rcases hAB with hLT | hEQ
      · left; exact profileLT_append_left (suffix := [an]) hLT
      · exfalso
        -- A = kcut k B. A has all < k; kcut k B has element ≥ k (head of B.dropWhile).
        have h_all_A : ∀ a ∈ A, a < k := by
          intro a ha
          have h_take : A.takeWhile (· < k) = A := List.takeWhile_eq_self_iff.mpr
            (List.dropWhile_eq_nil_iff.mp hA_drop)
          have := List.takeWhile_eq_self_iff.mp h_take a ha
          exact decide_eq_true_iff.mp this
        obtain ⟨hB, hB_rest, hB_drop_cons⟩ : ∃ hB hB_rest, B.dropWhile (· < k) = hB :: hB_rest := by
          rcases List.exists_cons_of_ne_nil hB_drop with ⟨hd, tl, h_eq⟩
          exact ⟨hd, tl, h_eq⟩
        have h_kB_has_ge : ∃ b ∈ kcut k B, k ≤ b := by
          have hkcut_B : kcut k B = B.takeWhile (· < k) ++ [hB] := by
            unfold kcut; rw [hB_drop_cons]
          refine ⟨hB, ?_, ?_⟩
          · rw [hkcut_B]; exact List.mem_append_right _ (List.mem_cons_self)
          · have : ¬ (hB < k) := dropWhile_head_ge hB_drop_cons
            omega
        obtain ⟨b, hb_mem, hb_ge⟩ := h_kB_has_ge
        exact absurd (h_all_A b (by rw [hEQ]; exact hb_mem)) (by omega)
  · rw [kcut_append_singleton_neg hA_drop]
    by_cases hB_drop : B.dropWhile (· < k) = []
    · rw [kcut_append_singleton_pos hB_drop]
      rw [show kcut k B = B from (kcut_eq_self_iff.mpr (Or.inl hB_drop))] at hAB
      have h_B_all_lt : ∀ b ∈ B, b < k := by
        intro b hb
        have h_take : B.takeWhile (· < k) = B := List.takeWhile_eq_self_iff.mpr
          (List.dropWhile_eq_nil_iff.mp hB_drop)
        have := List.takeWhile_eq_self_iff.mp h_take b hb
        exact decide_eq_true_iff.mp this
      obtain ⟨hA_hd, hA_rest, hA_drop_cons⟩ : ∃ hA hA_rest, A.dropWhile (· < k) = hA :: hA_rest := by
        rcases List.exists_cons_of_ne_nil hA_drop with ⟨hd, tl, h_eq⟩
        exact ⟨hd, tl, h_eq⟩
      have hkcut_A : kcut k A = A.takeWhile (· < k) ++ [hA_hd] := by
        unfold kcut; rw [hA_drop_cons]
      have h_kA_has_ge : ∃ a ∈ kcut k A, k ≤ a := by
        refine ⟨hA_hd, ?_, ?_⟩
        · rw [hkcut_A]; exact List.mem_append_right _ (List.mem_cons_self)
        · have : ¬ (hA_hd < k) := dropWhile_head_ge hA_drop_cons
          omega
      -- Every element of kcut k A is ≤ bo (kcut = A.takeWhile ++ [hA_hd], all from A, ≤ an ≤ bo).
      have h_kA_all_le_bo : ∀ x ∈ kcut k A, x ≤ bo := by
        intro x hx
        rw [hkcut_A] at hx
        rcases List.mem_append.mp hx with h_tw | h_last
        · -- x ∈ A.takeWhile (· < k) ⊆ A
          have h_in_A : x ∈ A := by
            have h_split : A.takeWhile (· < k) ++ A.dropWhile (· < k) = A := by simp
            rw [← h_split]; exact List.mem_append_left _ h_tw
          exact Nat.le_trans (hA x h_in_A) hle
        · -- x = hA_hd, hA_hd ∈ A
          simp only [List.mem_singleton] at h_last
          have h_in_A : hA_hd ∈ A := by
            have h_split : A.takeWhile (· < k) ++ A.dropWhile (· < k) = A := by simp
            rw [← h_split, hA_drop_cons]; exact List.mem_append_right _ (List.mem_cons_self)
          rw [h_last]
          exact Nat.le_trans (hA hA_hd h_in_A) hle
      rcases hAB with hLT | hEQ
      · -- hLT : profileLT (kcut k A) B. Two sub-cases: lex or equal-prefix+longer.
        unfold profileLT at hLT
        rcases hLT with hlex | ⟨heq, hgtr⟩
        · -- lex: extract t, use profileLT_append_right_of_lex.
          left
          have hlex' : ∃ t < min (kcut k A).length B.length,
              (kcut k A).take (t + 1) < B.take (t + 1) := by
            have hlex_lex : List.Lex (· < ·) ((kcut k A).take (min (kcut k A).length B.length))
                (B.take (min (kcut k A).length B.length)) :=
              (List.lt_iff_lex_lt _ _).mp hlex
            exact lex_take_exists_pos (Nat.min_le_left _ _) (Nat.min_le_right _ _) hlex_lex
          exact profileLT_append_right_of_lex (Or.inl hlex) hlex'
        · -- equal-prefix+longer: (kcut k A).take |B| = B, |kcut k A| > |B|.
          -- kcut k A = tw ++ [hA_hd], |tw| + 1 > |B| → |B| ≤ |tw|.
          -- B = tw.take |B|. kcutA[|B|] ≤ bo (all kcutA elements ≤ bo).
          -- |kcutA| ≥ |B|+1, so m' = |B|+1. Compare B ++ [kcutA[|B|]] vs B ++ [bo].
          set tw := A.takeWhile (· < k)
          have h_kA_len : (kcut k A).length = tw.length + 1 := by
            rw [hkcut_A]; simp [List.length_append, List.length_singleton]
          -- |B| ≤ |tw| (from hgtr : |kcutA| > |B| = |tw|+1 > |B|)
          have h_B_le_tw : B.length ≤ tw.length := by omega
          -- Convert heq to the clean form: (kcut k A).take B.length = B.
          -- heq : take (min |kcutA| |B|) kcutA = take (min |kcutA| |B|) B.
          -- min |kcutA| |B| = |B| (since |kcutA| > |B|). take |B| B = B.
          have h_heq_clean : (kcut k A).take B.length = B := by
            have h_min : min (kcut k A).length B.length = B.length := min_eq_right (Nat.le_of_lt hgtr)
            rw [h_min] at heq
            have h_take_B : B.take B.length = B := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
            rw [h_take_B] at heq; exact heq
          -- B = tw.take |B|
          have h_B_eq : B = tw.take B.length := by
            rw [hkcut_A] at h_heq_clean
            have h_take_split : (tw ++ [hA_hd]).take B.length = tw.take B.length := by
              rw [List.take_append_of_le_length h_B_le_tw]
            rw [h_take_split] at h_heq_clean; exact h_heq_clean.symm
          -- |B| < |kcutA| (from hgtr)
          have h_B_lt_kA : B.length < (kcut k A).length := hgtr
          -- kcutA[|B|] ≤ bo
          have h_kA_get_le_bo : (kcut k A).get ⟨B.length, h_B_lt_kA⟩ ≤ bo := by
            apply h_kA_all_le_bo
            exact List.get_mem _ _
          -- |kcutA| ≥ |B|+1
          have h_kA_ge : (kcut k A).length ≥ B.length + 1 := by omega
          -- m' = |B|+1
          have h_m' : min (kcut k A).length (B ++ [bo]).length = B.length + 1 := by
            simp only [List.length_append, List.length_singleton]
            exact min_eq_right h_kA_ge
          -- (B++[bo]).take (|B|+1) = B ++ [bo]
          have h_take_B_bo : (B ++ [bo]).take (B.length + 1) = B ++ [bo] :=
            List.take_of_length_le (by simp [List.length_append, List.length_singleton])
          -- kcutA.take (|B|+1) = B ++ [kcutA[|B|]]
          have h_take_kA : (kcut k A).take (B.length + 1) = B ++ [(kcut k A).get ⟨B.length, h_B_lt_kA⟩] := by
            have h1 : (kcut k A).take (B.length + 1) =
                (kcut k A).take B.length ++ [(kcut k A).get ⟨B.length, h_B_lt_kA⟩] := by
              rw [List.take_add_one, List.getElem?_eq_getElem h_B_lt_kA, Option.toList_some]
              rfl
            rw [h1, h_heq_clean]
          -- Now compare B ++ [kcutA[|B|]] vs B ++ [bo].
          by_cases h_cmp : (kcut k A).get ⟨B.length, h_B_lt_kA⟩ < bo
          · left
            unfold profileLT
            rw [h_m']
            show List.take (B.length + 1) (kcut k A) < List.take (B.length + 1) (B ++ [bo]) ∨
                 (List.take (B.length + 1) (kcut k A) = List.take (B.length + 1) (B ++ [bo]) ∧
                  (kcut k A).length > (B ++ [bo]).length)
            rw [h_take_kA, h_take_B_bo]
            left
            exact (List.lt_iff_lex_lt _ _).mpr (lex_append_last B h_cmp)
          · have h_cmp_eq : (kcut k A).get ⟨B.length, h_B_lt_kA⟩ = bo := by omega
            by_cases h_kA_longer : (kcut k A).length > B.length + 1
            · left
              unfold profileLT
              rw [h_m']
              show List.take (B.length + 1) (kcut k A) < List.take (B.length + 1) (B ++ [bo]) ∨
                   (List.take (B.length + 1) (kcut k A) = List.take (B.length + 1) (B ++ [bo]) ∧
                    (kcut k A).length > (B ++ [bo]).length)
              rw [h_take_kA, h_take_B_bo, h_cmp_eq]
              right
              constructor
              · rfl
              · simp only [List.length_append, List.length_singleton]; exact h_kA_longer
            · right
              have h_kA_eq : (kcut k A).length = B.length + 1 := by omega
              have h_take_all : (kcut k A).take (kcut k A).length = kcut k A :=
                (List.take_eq_self_iff _).mpr (Nat.le_refl _)
              -- kcut k A = kcutA.take (|kcutA|) = kcutA.take (|B|+1) = B ++ [kcutA[|B|]] = B ++ [bo]
              show kcut k A = B ++ [bo]
              rw [← h_take_all, h_kA_eq, h_take_kA, h_cmp_eq]
      · exfalso
        obtain ⟨a, ha_mem, ha_ge⟩ := h_kA_has_ge
        exact absurd (h_B_all_lt a (by rw [← hEQ]; exact ha_mem)) (by omega)
    · rw [kcut_append_singleton_neg hB_drop]
      exact hAB



/-! ## hmono: cross-step profile monotonicity (det:1454–1496)

**Step monotonicity (hmono core, det:1468–1477):** The profile of ρ(i+1) in
c_{i+1} is `profileLEk k` the rankProfile of position `p` in c_i, where p
is the position whose child contains ρ(i+1).

This is the pipeline correspondence: step → prune → normalize preserves
the k-cut structure because:
- With `hfrozen`: all entries with rank < k survive prune (at most k exist,
  at least k survive → all survive).
- `normalize` preserves rank ordering (`normalize_rank_lt_iff`).
- Right children have ranks < poolSize, left children ≥ poolSize, so left
  children can't be parents of right children → parent chain among right
  children is self-contained and mirrors c_i's.
- Dense ranks ≤ original ranks (`normalize_dense_rank_le`) → pointwise ≤.
- Left children's dense rank ≥ k (`normalize_dense_rank_ge_of_frozen`).

**This is the hardest part of hmono** — it requires proving the rank-tree
path correspondence between the step output and c_i. The proof outline:
- Right-child case: k-cut in c_{i+1} has same length as c_i's k-cut
  (boundary preserved by hfrozen), each element ≤ (dense ≤ original) →
  `profileLEk_of_pointwise_le`.
- Left-child case: k-cut in c_{i+1} is either same length and pointwise ≤
  (if some ancestor has rank ≥ k), or extended by a rank ≥ k (if all
  ancestors have rank < k) → `profileLEk_append_ge` or
  `profileLEk_of_pointwise_le`.
- In both cases, `profileLEk_trans` with `profile_monotone` (p ≤ pos_i)
  gives the final result. -/
set_option maxHeartbeats 800000 in
lemma hmono_step (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i : ℕ)
    (hpool : k ≤ (macroStateSeq nba ms0 w htrans i).poolSize)
    (hfrozen_i : k ≤ List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice))
    (hdom_i : k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank) :
    profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (profileAt nba w haccept ms0 hinit htrans i) := by
  let ρ := acceptingRun nba w haccept
  let ms_i := macroStateSeq nba ms0 w htrans i
  let c_i := ms_i.comp
  let poolSize := ms_i.poolSize
  have h_rc_i := run_containment nba w haccept ms0 hinit htrans i
  have h_rc_i1 := run_containment nba w haccept ms0 hinit htrans (i + 1)
  have h_tr := acceptingRun_trans nba w haccept i
  -- Step 1: ρ(i) is at position pos_i in c_i
  have h_pos_i : ∃ pos_i : Fin c_i.arity,
      c_i.idxOf (ρ i) = some pos_i ∧ ρ i ∈ c_i.sets pos_i := by
    rw [Component.Q_t, Set.mem_iUnion] at h_rc_i
    obtain ⟨pos_i, hpos_i⟩ := h_rc_i
    refine ⟨pos_i, ?_, hpos_i⟩
    have h : ∃ j : Fin c_i.arity, ρ i ∈ c_i.sets j := ⟨pos_i, hpos_i⟩
    show (if h : ∃ j : Fin c_i.arity, ρ i ∈ c_i.sets j
          then some (Classical.choose h) else none) = some pos_i
    rw [dif_pos h]
    apply congrArg
    exact c_i.idxOf_unique (Classical.choose_spec h) hpos_i
  obtain ⟨pos_i, hidx_i, h_rho_in_pos_i⟩ := h_pos_i
  -- profileAt i = rankProfile c_i pos_i
  have h_at_i : profileAt nba w haccept ms0 hinit htrans i = rankProfile c_i pos_i := by
    unfold profileAt rankProfileOf
    rw [hidx_i]
  -- Step 2: ρ(i+1) ∈ setImage(c_i.sets pos_i, w i)
  have h_img_pos : ρ (i+1) ∈ nba.setImage (c_i.sets pos_i) (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rho_in_pos_i, h_tr⟩
  -- Step 3: ρ(i+1) ∈ reducedSucc(c_i, p, w i) for some p ≤ pos_i
  have h_img_qt : ρ (i+1) ∈ nba.setImage c_i.Q_t (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rc_i, h_tr⟩
  have h_eq_union : (⋃ j : Fin c_i.arity, reducedSucc nba c_i j (w i))
      = nba.setImage c_i.Q_t (w i) :=
    reducedSucc_union_eq_image nba c_i (w i)
  rw [← h_eq_union] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  -- Key: p ≤ pos_i (if p > pos_i, then S_{pos_i} ⊆ leftUnion p,
  -- so setImage(S_{pos_i}) ⊆ setImage(leftUnion p), contradicting reducedSucc)
  have hp_le : (p : ℕ) ≤ (pos_i : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_i : ℕ) < p := by omega
    -- S_{pos_i} ⊆ leftUnion c_i p (since pos_i < p)
    have h_subset : c_i.sets pos_i ⊆ leftUnion c_i p := by
      intro q hq
      simp only [leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_i, hp_gt⟩, hq⟩
    -- setImage(S_{pos_i}) ⊆ setImage(leftUnion p)
    have h_img_subset : nba.setImage (c_i.sets pos_i) (w i)
        ⊆ nba.setImage (leftUnion c_i p) (w i) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    -- ρ(i+1) ∈ setImage(leftUnion p) (from h_img_pos + subset)
    have h_in_left : ρ (i+1) ∈ nba.setImage (leftUnion c_i p) (w i) :=
      h_img_subset h_img_pos
    -- reducedSucc(c_i, p) = setImage(S_p) \ setImage(leftUnion p)
    -- So ρ(i+1) ∈ setImage(leftUnion p) → ρ(i+1) ∉ reducedSucc(c_i, p)
    rw [reducedSucc] at hp_reduced
    exact absurd h_in_left hp_reduced.2
  -- Step 4: Step monotonicity (the pipeline correspondence)
  have h_step_mono : profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (rankProfile c_i p) := by
    -- Pipeline setup
    let ps := step nba c_i (w i)
    let pr := prune ps
    let ns := normalize pr.slice
    have hps_nodup : (ps.map (·.r)).Nodup := step_ranks_nodup_gen nba c_i (w i)
    have hpr_nodup : ((pr.slice).map (·.r)).Nodup := prune_ranks_nodup ps hps_nodup
    -- Injectivity for normalize lemmas
    have h_inj : ∀ (a b : ℕ) (ha : a < pr.slice.length) (hb : b < pr.slice.length),
        a ≠ b → (pr.slice[a]'ha).r ≠ (pr.slice[b]'hb).r := by
      intro a b ha hb hab hcon
      have hpw : (pr.slice.map (·.r)).Pairwise (· ≠ ·) := hpr_nodup
      have hmap_len : (pr.slice.map (·.r)).length = pr.slice.length := by simp
      have hget_a : (pr.slice.map (·.r))[a]'(by rw [hmap_len]; exact ha) = (pr.slice[a]'ha).r := by
        simp only [List.getElem_map]
      have hget_b : (pr.slice.map (·.r))[b]'(by rw [hmap_len]; exact hb) = (pr.slice[b]'hb).r := by
        simp only [List.getElem_map]
      by_contra hne
      have hlt : a < b ∨ b < a := by omega
      rcases hlt with hlt | hgt
      · have := List.pairwise_iff_getElem.mp hpw a b (by rw [hmap_len]; exact ha) (by rw [hmap_len]; exact hb) hlt
        rw [hget_a, hget_b] at this
        exact absurd hcon this
      · have := List.pairwise_iff_getElem.mp hpw b a (by rw [hmap_len]; exact hb) (by rw [hmap_len]; exact ha) hgt
        rw [hget_b, hget_a] at this
        exact absurd hcon.symm this
    -- The step output has the right-child entry of p
    have h_rc_mem : ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ ∈ ps :=
      rightChild_rank_is_original nba c_i p (w i)
    -- Shared machinery (used by both the left- and right-child cases):
    -- the transition component, the position map ψ, and the ANC <k correspondence.
    have hns_len : ns.length = pr.slice.length := normalize_length pr.slice
    let c_i1 := macroTransition nba ms_i (w i) (htrans i ms_i)
    have hc_i1_arity : c_i1.comp.arity = ns.length := by
      show (macroTransition nba ms_i (w i) (htrans i ms_i)).comp.arity = ns.length
      rfl
    have hdom_ps : k ≤ (prune ps).domRank := hdom_i
    have h_parent_stays : ∀ j : Fin c_i.arity, (c_i.rank j : ℕ) < k →
        ∀ q : Fin c_i.arity, c_i.parent j = some q → (c_i.rank q : ℕ) < k := by
      intro j hjk q hpar; have := parent_rank_lt c_i hpar; omega
    open Classical in
    let ψ : Fin c_i.arity → Fin c_i1.comp.arity := fun j =>
      if hjk : (c_i.rank j : ℕ) < k then
        have h_surv := rc_survives_position nba c_i (w i) k j hdom_ps hjk
        have h_idx : h_surv.choose < c_i1.comp.arity := by
          have h := h_surv.choose_spec.choose
          have h3 : c_i1.comp.arity = pr.slice.length := hc_i1_arity.trans hns_len
          exact h.trans_eq h3.symm
        ⟨h_surv.choose, h_idx⟩
      else ⟨0, c_i1.comp.arity_pos⟩
    have h_ψ_rank : ∀ j, (c_i.rank j : ℕ) < k →
        (c_i1.comp.rank (ψ j) : ℕ) ≤ (c_i.rank j : ℕ) := by
      intro j hjk
      unfold ψ
      rw [dif_pos hjk]
      -- ψ j = ⟨(rc_survives_position ... j ...).choose, _⟩
      have h_surv := rc_survives_position nba c_i (w i) k j hdom_ps hjk
      have h_choose_pr := h_surv.choose_spec.choose
      have h_choose_ns : h_surv.choose < ns.length :=
        h_choose_pr.trans_eq hns_len.symm
      have h_choose_c_i1 : h_surv.choose < c_i1.comp.arity := by
        rw [hc_i1_arity]; exact h_choose_ns
      -- c_i1.rank ⟨choose, _⟩ = (ns.get ⟨choose, _⟩).r (by macroTransition_rank_eq_r)
      have h_pos : 0 < (normalize (prune (step nba ms_i.comp (w i))).slice).length :=
        htrans i ms_i
      have h_rank_def : (c_i1.comp.rank ⟨h_surv.choose, h_choose_c_i1⟩ : ℕ) =
          (ns.get ⟨h_surv.choose, h_choose_ns⟩).r := by
        have := macroTransition_rank_eq_r nba ms_i (w i) h_pos
          ⟨h_surv.choose, h_choose_c_i1⟩
        simp only [List.get_eq_getElem] at this
        convert this using 2 <;> rfl
      rw [h_rank_def]
      -- (ns.get _).r ≤ (pr.slice.get _).r (normalize_dense_rank_le)
      have h_norm_le : (ns.get ⟨h_surv.choose, h_choose_ns⟩).r ≤
          (pr.slice.get ⟨h_surv.choose, h_choose_pr⟩).r := by
        have h1 := normalize_dense_rank_le pr.slice h_surv.choose h_choose_pr h_inj
        convert h1 using 1 <;> rfl
      -- (pr.slice.get _).r ≤ c_i.rank j (from h_surv)
      have h_pr_le : (pr.slice.get ⟨h_surv.choose, h_choose_pr⟩).r ≤ (c_i.rank j : ℕ) :=
        h_surv.choose_spec.choose_spec.2
      exact Nat.le_trans h_norm_le h_pr_le
    have h_ψ_parent : ∀ j, (c_i.rank j : ℕ) < k →
        c_i1.comp.parent (ψ j) = Option.map ψ (c_i.parent j) := by
      intro j hjk
      have h_pos : 0 < (normalize (prune (step nba ms_i.comp (w i))).slice).length :=
        htrans i ms_i
      have hc_i1_pr : c_i1.comp.arity = pr.slice.length := hc_i1_arity.trans hns_len
      have h_ψ_pr_lt : ∀ j', (c_i.rank j' : ℕ) < k → (ψ j').val < pr.slice.length := by
        intro j' hjk'; rw [← hc_i1_pr]; exact (ψ j').isLt
      have h_ψ_val : ∀ j' (hjk' : (c_i.rank j' : ℕ) < k),
          (ψ j').val = (rc_survives_position nba c_i (w i) k j' hdom_ps hjk').choose := by
        intro j' hjk'; unfold ψ; rw [dif_pos hjk']
      have h_ψ_s : ∀ j' (hjk' : (c_i.rank j' : ℕ) < k),
          (pr.slice.get ⟨(ψ j').val, h_ψ_pr_lt j' hjk'⟩).s = rightChild nba c_i j' (w i) := by
        intro j' hjk'
        have h_surv := rc_survives_position nba c_i (w i) k j' hdom_ps hjk'
        obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
          rc_survives_position_exact nba c_i (w i) k j' hdom_ps hjk'
        have hinj := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
        have h_surv_s : (pr.slice.get ⟨h_surv.choose, h_surv.choose_spec.choose⟩).s =
            rightChild nba c_i j' (w i) := h_surv.choose_spec.choose_spec.1
        have h_choose_eq_idx : h_surv.choose = idx :=
          hinj h_surv.choose idx h_surv.choose_spec.choose hidx (h_surv_s.trans hidx_s.symm)
        have h_val_eq_idx : (ψ j').val = idx :=
          (h_ψ_val j' hjk').trans h_choose_eq_idx
        subst h_val_eq_idx
        exact hidx_s
      have h_ψ_r_exact : ∀ j' (hjk' : (c_i.rank j' : ℕ) < k),
          (pr.slice.get ⟨(ψ j').val, h_ψ_pr_lt j' hjk'⟩).r = (c_i.rank j' : ℕ) := by
        intro j' hjk'
        have h_surv := rc_survives_position nba c_i (w i) k j' hdom_ps hjk'
        obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
          rc_survives_position_exact nba c_i (w i) k j' hdom_ps hjk'
        have h_ψ_s' : (pr.slice.get ⟨(ψ j').val, h_ψ_pr_lt j' hjk'⟩).s = rightChild nba c_i j' (w i) :=
          h_ψ_s j' hjk'
        have hinj := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
        have h_eq_pos : (ψ j').val = idx :=
          hinj (ψ j').val idx (h_ψ_pr_lt j' hjk') hidx (h_ψ_s'.trans hidx_s.symm)
        have : (pr.slice.get ⟨(ψ j').val, h_ψ_pr_lt j' hjk'⟩).r =
            (pr.slice.get ⟨idx, hidx⟩).r := by subst h_eq_pos; rfl
        rw [this, hidx_r]
      have h_ψ_pos_lt : ∀ j₁ j₂, (c_i.rank j₁ : ℕ) < k → (c_i.rank j₂ : ℕ) < k →
          (j₁ : ℕ) < (j₂ : ℕ) → (ψ j₁ : ℕ) < (ψ j₂ : ℕ) := by
        intro j₁ j₂ hj₁ hj₂ hjj
        exact rc_pos_monotone nba c_i (w i) k hdom_ps j₁ j₂ hj₁ hj₂ hjj
          (ψ j₁).val (h_ψ_pr_lt j₁ hj₁) (h_ψ_s j₁ hj₁)
          (ψ j₂).val (h_ψ_pr_lt j₂ hj₂) (h_ψ_s j₂ hj₂)
      have h_classify : ∀ (z : ℕ) (hz : z < (prune ps).slice.length),
          (pr.slice[z]'hz).r < k →
          ∃ m : Fin c_i.arity, (c_i.rank m : ℕ) = (pr.slice[z]'hz).r ∧ (c_i.rank m : ℕ) < k := by
        intro z hz hr_z
        have hr_mem : (pr.slice[z]'hz).r ∈ (prune ps).slice.map (·.r) :=
          List.mem_map.mpr ⟨pr.slice[z]'hz, List.getElem_mem hz, rfl⟩
        have hr_dom : (pr.slice[z]'hz).r < (prune ps).domRank := hr_z.trans_le hdom_ps
        obtain ⟨e, he_mem, he_ne, he_r⟩ :=
          surviving_rank_below_domRank_from_nonempty ps (pr.slice[z]'hz).r hr_mem hr_dom
        have he_lt_pool : e.r < (macroStateSeq nba ms0 w htrans i).poolSize := by
          rw [he_r]; exact hr_z.trans_le hpool
        obtain ⟨m, hm_s, hm_r⟩ := step_rank_lt_poolSize_is_rightChild nba c_i (w i) e he_mem he_lt_pool
        refine ⟨m, ?_, ?_⟩
        · exact hm_r.symm.trans he_r
        · rw [← hm_r, he_r]; exact hr_z
      have h_rank_def : ∀ (i' : Fin c_i1.comp.arity),
          (c_i1.comp.rank i' : ℕ) = (ns.get ⟨i'.val, (by rw [← hc_i1_arity]; exact i'.isLt)⟩).r := by
        intro i'
        have := macroTransition_rank_eq_r nba ms_i (w i) h_pos i'
        simp only [List.get_eq_getElem] at this
        convert this using 2 <;> rfl
      have h_norm_lt_iff : ∀ (a b : Fin c_i1.comp.arity),
          (pr.slice[a]'(by rw [← hc_i1_pr]; exact a.isLt)).r <
          (pr.slice[b]'(by rw [← hc_i1_pr]; exact b.isLt)).r ↔
          (c_i1.comp.rank a : ℕ) < (c_i1.comp.rank b : ℕ) := by
        intro a b
        have ha : a.val < pr.slice.length := by rw [← hc_i1_pr]; exact a.isLt
        have hb : b.val < pr.slice.length := by rw [← hc_i1_pr]; exact b.isLt
        have hns_a : a.val < ns.length := hns_len ▸ ha
        have hns_b : b.val < ns.length := hns_len ▸ hb
        have ha_rk : (c_i1.comp.rank a : ℕ) = (ns.get ⟨a.val, hns_a⟩).r := h_rank_def a
        have hb_rk : (c_i1.comp.rank b : ℕ) = (ns.get ⟨b.val, hns_b⟩).r := h_rank_def b
        constructor
        · intro hlt
          have h : (ns.get ⟨a.val, hns_a⟩).r < (ns.get ⟨b.val, hns_b⟩).r :=
            (normalize_rank_lt_iff pr.slice a.val b.val ha hb h_inj).mp hlt
          omega
        · intro hlt
          have h : (ns.get ⟨a.val, hns_a⟩).r < (ns.get ⟨b.val, hns_b⟩).r := by omega
          exact (normalize_rank_lt_iff pr.slice a.val b.val ha hb h_inj).mpr h
      have h_norm_le_iff : ∀ (a b : Fin c_i1.comp.arity),
          (pr.slice[a]'(by rw [← hc_i1_pr]; exact a.isLt)).r ≤
          (pr.slice[b]'(by rw [← hc_i1_pr]; exact b.isLt)).r ↔
          (c_i1.comp.rank a : ℕ) ≤ (c_i1.comp.rank b : ℕ) := by
        intro a b
        have ha : a.val < pr.slice.length := by rw [← hc_i1_pr]; exact a.isLt
        have hb : b.val < pr.slice.length := by rw [← hc_i1_pr]; exact b.isLt
        have hns_a : a.val < ns.length := hns_len ▸ ha
        have hns_b : b.val < ns.length := hns_len ▸ hb
        have ha_rk : (c_i1.comp.rank a : ℕ) = (ns.get ⟨a.val, hns_a⟩).r := h_rank_def a
        have hb_rk : (c_i1.comp.rank b : ℕ) = (ns.get ⟨b.val, hns_b⟩).r := h_rank_def b
        constructor
        · intro hle
          have h : (ns.get ⟨a.val, hns_a⟩).r ≤ (ns.get ⟨b.val, hns_b⟩).r :=
            (normalize_rank_le_iff pr.slice a.val b.val ha hb h_inj).mp hle
          omega
        · intro hle
          have h : (ns.get ⟨a.val, hns_a⟩).r ≤ (ns.get ⟨b.val, hns_b⟩).r := by omega
          exact (normalize_rank_le_iff pr.slice a.val b.val ha hb h_inj).mpr h
      -- Main case split on c_i.parent j
      by_cases hpar : c_i.parent j = none
      · -- None case: no smaller rank to the right of j in c_i
        rw [hpar, Option.map_none]
        by_contra hne
        obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne
        have hz'_eq : c_i1.comp.parent (ψ j) = some z' := hz'.symm
        have h_psi_lt_z : (ψ j : ℕ) < z' := parent_right_of c_i1.comp hz'_eq
        have h_rk_z_lt : c_i1.comp.rank z' < c_i1.comp.rank (ψ j) :=
          parent_rank_lt c_i1.comp hz'_eq
        have h_rk_psi_le : (c_i1.comp.rank (ψ j) : ℕ) ≤ (c_i.rank j : ℕ) :=
          h_ψ_rank j hjk
        have h_rk_z_lt_k : (c_i1.comp.rank z' : ℕ) < k := by
          have : (c_i1.comp.rank z' : ℕ) < (c_i1.comp.rank (ψ j) : ℕ) :=
            Fin.lt_def.mpr h_rk_z_lt
          omega
        have hz'_pr : z'.val < pr.slice.length := by
          rw [← hc_i1_pr]; exact z'.isLt
        have h_psi_pr : (ψ j).val < pr.slice.length := h_ψ_pr_lt j hjk
        have h_pr_z_lt_psi : (pr.slice[z'.val]'hz'_pr).r < (pr.slice[(ψ j).val]'h_psi_pr).r :=
          h_norm_lt_iff z' (ψ j) |>.mpr (Fin.lt_def.mpr h_rk_z_lt)
        have h_pr_psi_r : (pr.slice[(ψ j).val]'h_psi_pr).r = (c_i.rank j : ℕ) :=
          h_ψ_r_exact j hjk
        have h_pr_z_lt_k : (pr.slice[z'.val]'hz'_pr).r < k := by
          rw [h_pr_psi_r] at h_pr_z_lt_psi; omega
        obtain ⟨m, hm_rk, hm_lt_k⟩ := h_classify z'.val hz'_pr h_pr_z_lt_k
        have h_psi_m_pr : (pr.slice[(ψ m).val]'(h_ψ_pr_lt m hm_lt_k)).r = (c_i.rank m : ℕ) :=
          h_ψ_r_exact m hm_lt_k
        have h_z_eq_psi_m : z'.val = (ψ m).val := by
          by_contra hne_zm
          exact h_inj z'.val (ψ m).val hz'_pr (h_ψ_pr_lt m hm_lt_k) hne_zm
            (by rw [h_psi_m_pr, hm_rk.symm])
        have h_psi_j_lt_psi_m : (ψ j : ℕ) < (ψ m : ℕ) := by
          have : (ψ m : ℕ) = z'.val := h_z_eq_psi_m.symm
          omega
        have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
          by_contra hne_jm
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
          · have := h_ψ_pos_lt m j hm_lt_k hjk hmlt; omega
          · have : m = j := Fin.ext hmeq; subst this; omega
        have h_rank_le : c_i.rank j ≤ c_i.rank m :=
          parent_none_no_smaller c_i hpar h_j_lt_m
        have h_pr_z_r : (pr.slice[z'.val]'hz'_pr).r = (c_i.rank m : ℕ) := hm_rk.symm
        rw [h_pr_z_r, h_pr_psi_r] at h_pr_z_lt_psi
        have : (c_i.rank j : ℕ) ≤ (c_i.rank m : ℕ) := Fin.le_def.mpr h_rank_le
        omega
      · -- Some case: c_i.parent j = some q
        obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
        have hpar_eq : c_i.parent j = some q := hq.symm
        rw [hpar_eq, Option.map_some]
        have hj_lt_q : (j : ℕ) < q := parent_right_of c_i hpar_eq
        have hq_rk_lt : c_i.rank q < c_i.rank j := parent_rank_lt c_i hpar_eq
        have hq_lt_k : (c_i.rank q : ℕ) < k := h_parent_stays j hjk q hpar_eq
        have h_psi_lt : (ψ j : ℕ) < (ψ q : ℕ) :=
          h_ψ_pos_lt j q hjk hq_lt_k hj_lt_q
        have h_psi_pr_j : (ψ j).val < pr.slice.length := h_ψ_pr_lt j hjk
        have h_psi_pr_q : (ψ q).val < pr.slice.length := h_ψ_pr_lt q hq_lt_k
        have h_pr_q_r : (pr.slice[(ψ q).val]'h_psi_pr_q).r = (c_i.rank q : ℕ) :=
          h_ψ_r_exact q hq_lt_k
        have h_pr_j_r : (pr.slice[(ψ j).val]'h_psi_pr_j).r = (c_i.rank j : ℕ) :=
          h_ψ_r_exact j hjk
        have h_pr_q_lt_j : (pr.slice[(ψ q).val]'h_psi_pr_q).r < (pr.slice[(ψ j).val]'h_psi_pr_j).r := by
          rw [h_pr_q_r, h_pr_j_r]; exact Fin.lt_def.mpr hq_rk_lt
        have h_rk_q_lt_j : (c_i1.comp.rank (ψ q) : ℕ) < (c_i1.comp.rank (ψ j) : ℕ) :=
          h_norm_lt_iff (ψ q) (ψ j) |>.mp h_pr_q_lt_j
        have hmin : ∀ (k' : Fin c_i1.comp.arity),
            (ψ j : ℕ) < k' → (k' : ℕ) < (ψ q : ℕ) →
            c_i1.comp.rank (ψ j) ≤ c_i1.comp.rank k' := by
          intro k' hkj' hkq'
          have hk'_pr : k'.val < pr.slice.length := by rw [← hc_i1_pr]; exact k'.isLt
          by_cases hr_k' : (pr.slice[k'.val]'hk'_pr).r < k
          · obtain ⟨m, hm_rk, hm_lt_k⟩ := h_classify k'.val hk'_pr hr_k'
            have h_psi_m_pr : (pr.slice[(ψ m).val]'(h_ψ_pr_lt m hm_lt_k)).r = (c_i.rank m : ℕ) :=
              h_ψ_r_exact m hm_lt_k
            have h_k'_eq_psi_m : k'.val = (ψ m).val := by
              by_contra hne_km
              exact h_inj k'.val (ψ m).val hk'_pr (h_ψ_pr_lt m hm_lt_k) hne_km
                (by rw [h_psi_m_pr, hm_rk.symm])
            have h_psi_j_lt_m : (ψ j : ℕ) < (ψ m : ℕ) := by
              have : (ψ m : ℕ) = k'.val := h_k'_eq_psi_m.symm; omega
            have h_psi_m_lt_q : (ψ m : ℕ) < (ψ q : ℕ) := by
              have : (ψ m : ℕ) = k'.val := h_k'_eq_psi_m.symm; omega
            have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
              by_contra hne_jm
              rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
              · have := h_ψ_pos_lt m j hm_lt_k hjk hmlt; omega
              · have : m = j := Fin.ext hmeq; subst this; omega
            have h_m_lt_q : (m : ℕ) < (q : ℕ) := by
              by_contra hne_mq
              rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_mq) with hqlt | hmeq
              · have := h_ψ_pos_lt q m hq_lt_k hm_lt_k hqlt; omega
              · have : q = m := Fin.ext hmeq; subst this; omega
            have h_rk_j_le_m : c_i.rank j ≤ c_i.rank m :=
              parent_interval c_i hpar_eq h_j_lt_m h_m_lt_q
            have h_pr_k'_r : (pr.slice[k'.val]'hk'_pr).r = (c_i.rank m : ℕ) := hm_rk.symm
            have h_pr_j_val : (pr.slice[(ψ j).val]'h_psi_pr_j).r = (c_i.rank j : ℕ) := h_pr_j_r
            have h_le_pr : (pr.slice[(ψ j).val]'h_psi_pr_j).r ≤ (pr.slice[k'.val]'hk'_pr).r := by
              rw [h_pr_j_val, h_pr_k'_r]; exact Fin.le_def.mpr h_rk_j_le_m
            exact h_norm_le_iff (ψ j) k' |>.mp h_le_pr
          · have h_pr_j_val : (pr.slice[(ψ j).val]'h_psi_pr_j).r = (c_i.rank j : ℕ) := h_pr_j_r
            have h_le_pr : (pr.slice[(ψ j).val]'h_psi_pr_j).r ≤ (pr.slice[k'.val]'hk'_pr).r := by
              rw [h_pr_j_val]; have : (pr.slice[k'.val]'hk'_pr).r ≥ k := Nat.not_lt.mp hr_k'; omega
            exact h_norm_le_iff (ψ j) k' |>.mp h_le_pr
        exact parent_eq_some c_i1.comp h_psi_lt (Fin.lt_def.mpr h_rk_q_lt_j) hmin

    rw [reducedSucc_eq_leftChild_union_rightChild] at hp_reduced
    rw [Set.mem_union] at hp_reduced
    rcases hp_reduced with h_left | h_right
    · -- Left-child case: ρ(i+1) ∈ leftChild(c_i, p, w_i)
      -- Left-child case: ρ(i+1) ∈ leftChild(c_i, p, w_i).
      -- The LC entry ⟨leftChild, poolSize+p⟩ is in ps (leftChild_rank_is_fresh),
      -- nonempty (ρ(i+1) witness), survives prune with rank ≤ poolSize+p.
      -- Its slice rank is ≥ k: if consolidated down, it's green → ≥ domRank ≥ k.
      have h_lc_mem : ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ ∈ ps :=
        leftChild_rank_is_fresh nba c_i p (w i)
      have h_lc_nonempty : (leftChild nba c_i p (w i)).Nonempty := ⟨ρ (i+1), h_left⟩
      obtain ⟨e_lc, h_lc_surv_mem, h_lc_surv_s, h_lc_surv_le⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ h_lc_mem h_lc_nonempty
      -- The slice rank of the surviving LC entry is ≥ k
      have h_lc_rank_ge_k : k ≤ e_lc.r := by
        by_cases hrk : e_lc.r < k
        · -- e_lc.r < k ≤ domRank → the LC entry was consolidated → green
          -- → domRank ≤ e_lc.r < k — contradiction with domRank ≥ k.
          have h_lt_orig : e_lc.r ≠ poolSize + (p : ℕ) := by
            have hpool : k ≤ poolSize := hpool
            omega
          have hunique : ∀ e' ∈ ps, e'.s = leftChild nba c_i p (w i) →
              e'.r = poolSize + (p : ℕ) := by
            intro e' he' hs'
            have hpw := step_pairwise_disjoint nba c_i (w i)
            obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he'
            obtain ⟨ilc, hilc, hgetlc⟩ := List.mem_iff_getElem.mp h_lc_mem
            have hget'' : List.get (step nba c_i (w i)) ⟨i', hi'⟩ = e' := by
              rw [List.get_eq_getElem]; exact hget'
            have hgetlc' : List.get (step nba c_i (w i)) ⟨ilc, hilc⟩ =
                ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ := by
              rw [List.get_eq_getElem]; exact hgetlc
            have h_idx_eq : i' = ilc := by
              by_contra hne_idx
              rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
              · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨ilc, hilc⟩ hlt
                rw [hget'', hgetlc'] at h_pair
                have h2 : Disjoint e'.s (leftChild nba c_i p (w i)) := h_pair
                have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
                rw [hs', Set.inter_self] at h_inter
                exact absurd h_inter h_lc_nonempty.ne_empty
              · have h_pair := List.pairwise_iff_get.mp hpw ⟨ilc, hilc⟩ ⟨i', hi'⟩ hgt
                rw [hgetlc', hget''] at h_pair
                have h2 : Disjoint (leftChild nba c_i p (w i)) e'.s := h_pair
                have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
                rw [hs', Set.inter_self] at h_inter
                exact absurd h_inter h_lc_nonempty.ne_empty
            subst h_idx_eq
            have h := hget'.symm.trans hgetlc
            rw [h]
          have h_in_empty : e_lc.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
            consolidated_lt_original_in_ranksAtEmpty ps
              ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ h_lc_mem h_lc_nonempty
              hunique e_lc.r ⟨e_lc, h_lc_surv_mem, h_lc_surv_s, rfl⟩ h_lt_orig
          have h_r_in_slice : e_lc.r ∈ (prune ps).slice.map (·.r) :=
            List.mem_map.mpr ⟨e_lc, h_lc_surv_mem, rfl⟩
          have h_green : e_lc.r ∈ (prune ps).green :=
            (green_iff_in_slice_and_ranksAtEmpty ps e_lc.r).mpr ⟨h_r_in_slice, h_in_empty⟩
          have hdom := domRank_le_of_green ps e_lc.r h_green
          exact absurd (hdom_ps.trans hdom) (Nat.not_le.mpr hrk)
        · exact Nat.not_lt.mp hrk
      -- Set up the LC position in c_i1
      obtain ⟨u_lc_raw, hu_lc_mem, hu_lc_eq⟩ := List.mem_iff_getElem.mp h_lc_surv_mem
      have hu_lc_s : (pr.slice[u_lc_raw]'hu_lc_mem).s = leftChild nba c_i p (w i) := by
        rw [hu_lc_eq, h_lc_surv_s]
      have hu_lc_r : (pr.slice[u_lc_raw]'hu_lc_mem).r ≤ poolSize + (p : ℕ) := by
        rw [hu_lc_eq]; exact h_lc_surv_le
      have hu_lc_ns : u_lc_raw < ns.length := hns_len ▸ hu_lc_mem
      have hu_lc_ns_s : (ns[u_lc_raw]'hu_lc_ns).s = leftChild nba c_i p (w i) := by
        rw [normalize_get_s pr.slice u_lc_raw hu_lc_mem]; exact hu_lc_s
      have hu_lc_ns_r_le : (ns[u_lc_raw]'hu_lc_ns).r ≤ poolSize + (p : ℕ) := by
        have h1 := normalize_dense_rank_le pr.slice u_lc_raw hu_lc_mem h_inj
        exact Nat.le_trans h1 hu_lc_r
      have hu_lc_ns_r_ge_k : k ≤ (ns[u_lc_raw]'hu_lc_ns).r := by
        have h_pr_ge_k : k ≤ (pr.slice[u_lc_raw]'hu_lc_mem).r := by
          rw [hu_lc_eq]; exact h_lc_rank_ge_k
        exact normalize_dense_rank_ge_of_frozen pr.slice k u_lc_raw hu_lc_mem h_pr_ge_k hfrozen_i
      have hu_lc_c_i1 : u_lc_raw < c_i1.comp.arity := by rw [hc_i1_arity]; exact hu_lc_ns
      let u_lc : Fin c_i1.comp.arity := ⟨u_lc_raw, hu_lc_c_i1⟩
      have h_c_i1_sets_lc : c_i1.comp.sets u_lc = leftChild nba c_i p (w i) := by
        have hsets : c_i1.comp.sets u_lc = (ns.get u_lc).s := rfl
        have hu_get : (ns.get u_lc).s = (ns[u_lc_raw]'hu_lc_ns).s := rfl
        rw [hsets, hu_get, hu_lc_ns_s]
      have h_rho_in_c_i1_lc : ρ (i+1) ∈ c_i1.comp.sets u_lc := by
        rw [h_c_i1_sets_lc]; exact h_left
      have hidx_i1_lc : c_i1.comp.idxOf (ρ (i+1)) = some u_lc := by
        have h : ∃ j : Fin c_i1.comp.arity, ρ (i+1) ∈ c_i1.comp.sets j := ⟨u_lc, h_rho_in_c_i1_lc⟩
        show (if h : ∃ j : Fin c_i1.comp.arity, ρ (i+1) ∈ c_i1.comp.sets j
              then some (Classical.choose h) else none) = some u_lc
        rw [dif_pos h]
        apply congrArg
        exact c_i1.comp.idxOf_unique (Classical.choose_spec h) h_rho_in_c_i1_lc
      have h_at_i1_lc : profileAt nba w haccept ms0 hinit htrans (i + 1) =
          rankProfile c_i1.comp u_lc := by
        have h_rc_i1 : ρ (i+1) ∈ c_i1.comp.Q_t := by
          rw [Component.Q_t, Set.mem_iUnion]; exact ⟨u_lc, h_rho_in_c_i1_lc⟩
        show rankProfileOf c_i1.comp (ρ (i+1)) h_rc_i1 = rankProfile c_i1.comp u_lc
        unfold rankProfileOf
        rw [hidx_i1_lc]
      rw [h_at_i1_lc]
      by_cases hp_rank : (c_i.rank p : ℕ) < k
      · -- rank p < k: R(p) is nonempty (rank p < k ≤ domRank), so L(p) and R(p)
        -- are ADJACENT survivors in pr.slice, with R(p) < L(p) in rank.
        -- Hence parent u_lc = u_rc, and the result follows from
        -- profileLEk_append_ge (LC rank ≥ k) + the ANC chain (u_rc ≤ p) + transitivity.
        have h_rc_entry_nonempty : (rightChild nba c_i p (w i)).Nonempty :=
          nonempty_of_rank_lt_domRank ps
            ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩
            (rightChild_rank_is_original nba c_i p (w i))
            (by simp; exact hp_rank.trans_le hdom_ps)
        obtain ⟨e_rc, h_rc_surv_mem, h_rc_surv_s, h_rc_surv_le⟩ :=
          nonempty_entry_survives_prune_rank_le ps
            ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩
            (rightChild_rank_is_original nba c_i p (w i)) h_rc_entry_nonempty
        obtain ⟨u_rc_raw, hu_rc_mem, hu_rc_eq⟩ := List.mem_iff_getElem.mp h_rc_surv_mem
        have hu_rc_s : (pr.slice[u_rc_raw]'hu_rc_mem).s = rightChild nba c_i p (w i) := by
          rw [hu_rc_eq, h_rc_surv_s]
        have hu_rc_ns : u_rc_raw < ns.length := hns_len ▸ hu_rc_mem
        have hu_rc_fin : u_rc_raw < c_i1.comp.arity := by
          rw [hc_i1_arity, hns_len]; exact hu_rc_mem
        -- ψ p = u_rc (set uniqueness; both positions carry the rightChild set)
        have h_ψ_to_u_rc : ψ p = ⟨u_rc_raw, hu_rc_fin⟩ := by
          unfold ψ
          rw [dif_pos hp_rank]
          have h_surv := rc_survives_position nba c_i (w i) k p hdom_ps hp_rank
          have h_choose_pr : h_surv.choose < pr.slice.length := h_surv.choose_spec.choose
          have h_ch_elem : ((prune ps).slice[h_surv.choose]'h_choose_pr).s =
              rightChild nba c_i p (w i) := h_surv.choose_spec.choose_spec.1
          have h_rc_elem : ((prune ps).slice[u_rc_raw]'hu_rc_mem).s =
              rightChild nba c_i p (w i) := hu_rc_s
          have h_same := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
            h_surv.choose u_rc_raw h_choose_pr hu_rc_mem (h_ch_elem.trans h_rc_elem.symm)
          exact Fin.ext h_same
        -- The ANC chain: rp c_i1 (ψ p) ≤ rp c_i p (helpers now in shared scope)
        have h_chain : profileLEk k (rankProfile c_i1.comp (ψ p)) (rankProfile c_i p) :=
          cross_component_profileLEk_chain c_i c_i1.comp ψ
            (fun j => (c_i.rank j : ℕ) < k) h_ψ_rank h_ψ_parent h_parent_stays
            k p hp_rank
        -- Adjacency: u_rc_raw = u_lc_raw + 1 (L(p) at ps-index 2p, R(p) at 2p+1)
        have hinj' := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
        have hp2 : 2*(p:ℕ) < ps.length := by rw [step_length nba c_i (w i)]; omega
        have hp21 : 2*(p:ℕ)+1 < ps.length := by rw [step_length nba c_i (w i)]; omega
        have h_ps_2p : (ps[2*(p:ℕ)]'hp2) = ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ := by
          obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_leftChild nba c_i (w i) p)
          exact hget
        have h_ps_2p1 : (ps[2*(p:ℕ)+1]'hp21) =
            ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ := by
          obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c_i (w i) p)
          exact hget
        have h_lc_ps_nonempty : (ps[2*(p:ℕ)]'hp2).s.Nonempty := by
          rw [h_ps_2p]; exact h_lc_nonempty
        have h_rc_ps_nonempty : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
          rw [h_ps_2p1]; exact h_rc_entry_nonempty
        obtain ⟨a_lc, ha_lc, ha_lc_s, ha_lc_eq⟩ :=
          prune_slice_getElem_of_nonempty ps (2*(p:ℕ)) hp2 h_lc_ps_nonempty
        obtain ⟨a_rc, ha_rc, ha_rc_s, ha_rc_eq⟩ :=
          prune_slice_getElem_of_nonempty ps (2*(p:ℕ)+1) hp21 h_rc_ps_nonempty
        have ha_lc_s' : ((prune ps).slice[a_lc]'ha_lc).s = leftChild nba c_i p (w i) := by
          rw [ha_lc_s, h_ps_2p]
        have ha_rc_s' : ((prune ps).slice[a_rc]'ha_rc).s = rightChild nba c_i p (w i) := by
          rw [ha_rc_s, h_ps_2p1]
        have h_alc_ulc : a_lc = u_lc_raw :=
          hinj' a_lc u_lc_raw ha_lc hu_lc_mem (ha_lc_s'.trans hu_lc_s.symm)
        have h_arc_urc : a_rc = u_rc_raw :=
          hinj' a_rc u_rc_raw ha_rc hu_rc_mem (ha_rc_s'.trans hu_rc_s.symm)
        have h_take : ps.take (2*(p:ℕ)+1) = ps.take (2*(p:ℕ)) ++ [ps[2*(p:ℕ)]'hp2] := by
          rw [List.take_succ,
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
              decide_eq_true_iff.mpr h_lc_ps_nonempty
            simp [h_dec]
          rw [h2]
        have h_positions : u_rc_raw = u_lc_raw + 1 := by
          rw [← h_arc_urc, ← h_alc_ulc, ha_rc_eq, ha_lc_eq, h_count]
        -- u_rc as Fin
        let u_rc : Fin c_i1.comp.arity := ⟨u_rc_raw, hu_rc_fin⟩
        -- Rank comparison in pr.slice: (pr.slice[u_rc]).r = c_i.rank p (exact, via
        -- rc_survives_position_exact + set uniqueness: ψ p, u_rc and the exact-index
        -- all carry the rightChild set, hence the same slice position)
        have h_pr_rc_r : ((prune ps).slice[u_rc_raw]'hu_rc_mem).r = (c_i.rank p : ℕ) := by
          obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
            rc_survives_position_exact nba c_i (w i) k p hdom_ps hp_rank
          have hinj2 := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
          have h_idx_eq : idx = u_rc_raw :=
            hinj2 idx u_rc_raw hidx hu_rc_mem (hidx_s.trans hu_rc_s.symm)
          subst h_idx_eq
          exact hidx_r
        have h_pr_lc_r : k ≤ ((prune ps).slice[u_lc_raw]'hu_lc_mem).r := by
          rw [hu_lc_eq]; exact h_lc_rank_ge_k
        have h_pr_cmp : ((prune ps).slice[u_rc_raw]'hu_rc_mem).r <
            ((prune ps).slice[u_lc_raw]'hu_lc_mem).r := by
          rw [h_pr_rc_r]; omega
        -- ns rank comparison (order isomorphism)
        have h_ns_cmp : ((normalize pr.slice)[u_rc_raw]'(normalize_length pr.slice ▸ hu_rc_mem)).r <
            ((normalize pr.slice)[u_lc_raw]'(normalize_length pr.slice ▸ hu_lc_mem)).r :=
          (normalize_rank_lt_iff pr.slice u_rc_raw u_lc_raw hu_rc_mem hu_lc_mem h_inj).mp h_pr_cmp
        -- comp rank comparison
        have h_pos_h : 0 < (normalize (prune (step nba ms_i.comp (w i))).slice).length :=
          htrans i ms_i
        have h_comp_rc_r : (c_i1.comp.rank u_rc : ℕ) =
            (ns[u_rc_raw]'(normalize_length pr.slice ▸ hu_rc_mem)).r := by
          have h := macroTransition_rank_eq_r nba ms_i (w i) h_pos_h u_rc
          convert h using 2 <;> rfl
        have h_comp_lc_r : (c_i1.comp.rank u_lc : ℕ) =
            (ns[u_lc_raw]'(normalize_length pr.slice ▸ hu_lc_mem)).r := by
          have h := macroTransition_rank_eq_r nba ms_i (w i) h_pos_h u_lc
          convert h using 2 <;> rfl
        have h_comp_cmp : c_i1.comp.rank u_rc < c_i1.comp.rank u_lc := by
          rw [Fin.lt_def, h_comp_rc_r, h_comp_lc_r]; exact h_ns_cmp
        -- Minimality is trivial: no position strictly between u_lc and u_lc+1
        have hmin : ∀ (k' : Fin c_i1.comp.arity), (u_lc : ℕ) < k' → (k' : ℕ) < u_rc →
            c_i1.comp.rank u_lc ≤ c_i1.comp.rank k' := by
          intro k' h1 h2
          have h1' : u_lc_raw < (k' : ℕ) := h1
          have h2' : (k' : ℕ) < u_rc_raw := h2
          have : (k' : ℕ) = u_lc_raw + 1 := by omega
          omega
        -- parent u_lc = u_rc
        have h_par_eq : c_i1.comp.parent u_lc = some u_rc :=
          parent_eq_some c_i1.comp (by show u_lc_raw < u_rc_raw; omega) h_comp_cmp hmin
        -- rp u_lc = rp u_rc ++ [rank u_lc]
        have h_rp_eq : rankProfile c_i1.comp u_lc =
            rankProfile c_i1.comp u_rc ++ [(c_i1.comp.rank u_lc : ℕ)] :=
          rankProfile_cons_parent c_i1.comp h_par_eq
        -- rank u_lc ≥ k (ns rank ≥ k via hfrozen + comp rank = ns rank)
        have h_rank_lc_ge_k : k ≤ (c_i1.comp.rank u_lc : ℕ) := by
          rw [h_comp_lc_r]; exact hu_lc_ns_r_ge_k
        -- append_ge + chain + transitivity
        have h_app : profileLEk k (rankProfile c_i1.comp u_rc ++ [(c_i1.comp.rank u_lc : ℕ)])
            (rankProfile c_i1.comp u_rc) := profileLEk_append_ge h_rank_lc_ge_k
        rw [h_ψ_to_u_rc] at h_chain
        rw [h_rp_eq]
        exact profileLEk_trans k h_app h_chain
      · -- rank p ≥ k (left-child seam): needs the ≥k right-child result.
        sorry
    · -- Right-child case: ρ(i+1) ∈ rightChild(c_i, p, w_i)
      have h_rc_nonempty : (rightChild nba c_i p (w i)).Nonempty := ⟨ρ (i+1), h_right⟩
      obtain ⟨e_surv, h_surv_mem, h_surv_s, h_surv_le⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ h_rc_mem h_rc_nonempty
      obtain ⟨u_raw, hu_raw_mem, hu_raw_eq⟩ := List.mem_iff_getElem.mp h_surv_mem
      have hu_raw_s : (pr.slice[u_raw]'hu_raw_mem).s = rightChild nba c_i p (w i) := by
        rw [hu_raw_eq, h_surv_s]
      have hu_raw_r : (pr.slice[u_raw]'hu_raw_mem).r ≤ (c_i.rank p : ℕ) := by
        rw [hu_raw_eq]; exact h_surv_le
      have hu_ns : u_raw < ns.length := hns_len ▸ hu_raw_mem
      have hu_ns_s : (ns[u_raw]'hu_ns).s = rightChild nba c_i p (w i) := by
        rw [normalize_get_s pr.slice u_raw hu_raw_mem]; exact hu_raw_s
      have hu_ns_r_le : (ns[u_raw]'hu_ns).r ≤ (c_i.rank p : ℕ) := by
        have h1 := normalize_dense_rank_le pr.slice u_raw hu_raw_mem h_inj
        have h2 : (pr.slice[u_raw]'hu_raw_mem).r ≤ (c_i.rank p : ℕ) := hu_raw_r
        exact Nat.le_trans h1 h2
      have hu_c_i1 : u_raw < c_i1.comp.arity := by rw [hc_i1_arity]; exact hu_ns
      let u : Fin c_i1.comp.arity := ⟨u_raw, hu_c_i1⟩
      have h_c_i1_sets_u : c_i1.comp.sets u = rightChild nba c_i p (w i) := by
        have hsets : c_i1.comp.sets u = (ns.get u).s := rfl
        have hu_get : (ns.get u).s = (ns[u_raw]'hu_ns).s := rfl
        rw [hsets, hu_get, hu_ns_s]
      have h_rho_in_c_i1_u : ρ (i+1) ∈ c_i1.comp.sets u := by
        rw [h_c_i1_sets_u]; exact h_right
      have hidx_i1 : c_i1.comp.idxOf (ρ (i+1)) = some u := by
        have h : ∃ j : Fin c_i1.comp.arity, ρ (i+1) ∈ c_i1.comp.sets j := ⟨u, h_rho_in_c_i1_u⟩
        show (if h : ∃ j : Fin c_i1.comp.arity, ρ (i+1) ∈ c_i1.comp.sets j
              then some (Classical.choose h) else none) = some u
        rw [dif_pos h]
        apply congrArg
        exact c_i1.comp.idxOf_unique (Classical.choose_spec h) h_rho_in_c_i1_u
      have h_at_i1 : profileAt nba w haccept ms0 hinit htrans (i + 1) = rankProfile c_i1.comp u := by
        have h_rc_i1 : ρ (i+1) ∈ c_i1.comp.Q_t := by
          rw [Component.Q_t, Set.mem_iUnion]; exact ⟨u, h_rho_in_c_i1_u⟩
        show rankProfileOf c_i1.comp (ρ (i+1)) h_rc_i1 = rankProfile c_i1.comp u
        unfold rankProfileOf
        rw [hidx_i1]
      rw [h_at_i1]
      -- Thesis (det:1468-1496): the k-cut can only decrease through the pipeline.
      -- Step: right branch = same rank. Prune: domRank ≥ k → <k part unchanged.
      -- Normalize: closes gaps → lex smaller, same length.
      -- Under domRank ≥ k: <k ancestors' ranks are EXACTLY preserved (no <k red/green).
      -- The node's rank can only decrease (prune) or stay (exact survival if <k).
      -- So kcut(rp c_{i+1} u) ≤ kcut(rp c_i p): same <k prefix, boundary ≤.
      -- For c_i.rank p < k: entire profile <k, same length, pointwise ≤.
      -- For c_i.rank p ≥ k: <k prefix unchanged, boundary ≤.
      by_cases hp_rank : (c_i.rank p : ℕ) < k
      · -- ANC <k case: apply cross_component_profileLEk_chain with P j := c_i.rank j < k.
        have h_ψ_p : ψ p = u := by
          -- Both ψ p (via rc_survives_position's choose) and u (explicit survival)
          -- are positions in pr.slice with .s = rightChild c_i p (w i).
          -- Pairwise disjointness + nonemptiness of pr.slice sets force the
          -- position to be unique → ψ p = u.
          unfold ψ
          rw [dif_pos hp_rank]
          have h_surv := rc_survives_position nba c_i (w i) k p hdom_ps hp_rank
          have h_choose_pr : h_surv.choose < pr.slice.length := h_surv.choose_spec.choose
          have h_choose_s : (pr.slice.get ⟨h_surv.choose, h_choose_pr⟩).s =
              rightChild nba c_i p (w i) := h_surv.choose_spec.choose_spec.1
          have h_u_s : (pr.slice.get ⟨u_raw, hu_raw_mem⟩).s =
              rightChild nba c_i p (w i) := by
            rw [List.get_eq_getElem]; exact hu_raw_s
          have h_disjoint : ∀ (a b : Fin pr.slice.length),
              (pr.slice.get a).s = (pr.slice.get b).s → a = b := by
            intro a b h_eq
            have hpr_pw : (pr.slice).Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
              prune_slice_pairwise_disjoint ps (step_pairwise_disjoint nba c_i (w i))
            have h_ne_all : ∀ e ∈ pr.slice, e.s.Nonempty := prune_keeps_nonempty ps
            by_contra h_ne_ab
            have h_ne_val : (a : ℕ) ≠ (b : ℕ) := by
              intro hv; exact h_ne_ab (Fin.ext hv)
            have h_sigma : (a : ℕ) < (b : ℕ) ∨ (b : ℕ) < (a : ℕ) := by omega
            rcases h_sigma with hab | hba
            · have h_pair : Disjoint (pr.slice.get a).s (pr.slice.get b).s :=
                List.pairwise_iff_get.mp hpr_pw a b hab
              have h_ne_a : (pr.slice.get a).s.Nonempty :=
                h_ne_all _ (List.get_mem _ _)
              have h_inter : (pr.slice.get a).s ∩ (pr.slice.get b).s = ∅ :=
                Set.disjoint_iff_inter_eq_empty.mp h_pair
              rw [← h_eq, Set.inter_self] at h_inter
              exact absurd h_inter h_ne_a.ne_empty
            · have h_pair : Disjoint (pr.slice.get b).s (pr.slice.get a).s :=
                List.pairwise_iff_get.mp hpr_pw b a hba
              have h_ne_b : (pr.slice.get b).s.Nonempty :=
                h_ne_all _ (List.get_mem _ _)
              have h_inter : (pr.slice.get b).s ∩ (pr.slice.get a).s = ∅ :=
                Set.disjoint_iff_inter_eq_empty.mp h_pair
              rw [h_eq, Set.inter_self] at h_inter
              exact absurd h_inter h_ne_b.ne_empty
          have h_same_pos := h_disjoint ⟨h_surv.choose, h_choose_pr⟩ ⟨u_raw, hu_raw_mem⟩
            (by rw [h_choose_s, h_u_s])
          have h_choose_idx : h_surv.choose = u_raw := congrArg Fin.val h_same_pos
          exact Fin.ext h_choose_idx
        rw [← h_ψ_p]
        exact cross_component_profileLEk_chain c_i c_i1.comp ψ
          (fun j => (c_i.rank j : ℕ) < k) h_ψ_rank h_ψ_parent h_parent_stays
          k p hp_rank
      · -- ≥k seam: c_i.rank p ≥ k
        -- Derive (c_i1.comp.rank u : ℕ) ≤ (c_i.rank p : ℕ)
        have h_pos : 0 < (normalize (prune (step nba ms_i.comp (w i))).slice).length :=
          htrans i ms_i
        have h_rank_def : (c_i1.comp.rank u : ℕ) = (ns.get ⟨u_raw, hu_ns⟩).r := by
          have := macroTransition_rank_eq_r nba ms_i (w i) h_pos u
          simp only [List.get_eq_getElem] at this
          convert this using 2 <;> rfl
        have h_norm_le : (ns.get ⟨u_raw, hu_ns⟩).r ≤ (pr.slice.get ⟨u_raw, hu_raw_mem⟩).r := by
          have h1 := normalize_dense_rank_le pr.slice u_raw hu_raw_mem h_inj
          convert h1 using 1 <;> rfl
        have h_rank_u_le : (c_i1.comp.rank u : ℕ) ≤ (c_i.rank p : ℕ) := by
          rw [h_rank_def]; exact Nat.le_trans h_norm_le hu_raw_r
        have h_ge : k ≤ (c_i.rank p : ℕ) := Nat.not_lt.mp hp_rank
        -- Use profileLEk_append_ge + profileLEk_refl + profileLEk_trans
        -- rp c_i p = rp c_i (parent p) ++ [c_i.rank p] (if parent exists)
        -- profileLEk k (rp c_i (parent p)) (rp c_i p) since kcut same (rank p ≥ k dropped)
        -- Need: profileLEk k (rp c_i1 u) (rp c_i (parent p))
        -- If parent p has rank < k: this is cross_component_profileLEk_chain (but ψ not in scope)
        -- Direct: profileLEk k (rp c_i1 u) (rp c_i p) by showing kcut ≤
        -- Since rank p ≥ k: kcut(rp c_i p) = kcut of <k prefix of p's ancestors
        -- Since rank u ≤ rank p: either rank u ≥ k (kcut same) or rank u < k (kcut longer)
        -- In both cases profileLEk holds
        -- Use: profileLEk_append_ge gives profileLEk k (rp c_i p) (prefix) where prefix = rp without [rank p]
        -- And profileLEk_refl + profileLEk_trans
        -- Actually: profileLEk k (prefix ++ [r]) prefix (profileLEk_append_ge, r ≥ k)
        -- And profileLEk k (rp c_i1 u) prefix is what we need — but prefix is rp c_i (parent p)
        -- Without ψ, use the rank bound directly:
        -- If c_i1.comp.rank u ≥ k: kcut(rp c_i1 u) = kcut of u's <k ancestors = kcut of p's <k ancestors = kcut(rp c_i p)
        -- If c_i1.comp.rank u < k: kcut(rp c_i1 u) = kcut of u's <k ancestors ++ [rank u] = kcut(rp c_i p) ++ [rank u]
        --   → profileLT (longer) → profileLEk
        -- This requires the ANC correspondence which needs ψ... but ψ is in the <k branch.
        -- However, the ANC correspondence is a GENERAL fact: <k ranks are exactly preserved through
        -- the pipeline (prune_preserves_low_rank_nonempty + normalize_dense_rank).
        -- The <k prefix of rp c_i1 u = the <k ancestors' ranks in c_i1 = the same ranks as in c_i
        --   (by exact rank preservation for <k entries).
        -- And the <k prefix of rp c_i p = the <k ancestors' ranks in c_i.
        -- So the k-cuts are equal or left is longer.
        -- For a direct proof, use profileLEk_refl when rank u ≥ k, and profileLT when rank u < k.
        -- But we need to know the parent chains correspond... which is the ANC machinery.
        -- Since we can't access ψ here, let's just use the rank bound + profileLEk_append_ge:
        by_cases hpar_p : c_i.parent p = none
        · -- p is root: rp c_i p = [c_i.rank p], kcut = [] (rank p ≥ k)
          rw [rankProfile_root c_i hpar_p]
          -- goal: profileLEk k (rp c_i1 u) [c_i.rank p]
          -- kcut([c_i.rank p]) = [c_i.rank p] (boundary included, kcut_singleton)
          sorry
        · -- p has parent
          obtain ⟨parent_p, hpar_eq⟩ := Option.ne_none_iff_exists.mp hpar_p
          have hpar_eq : c_i.parent p = some parent_p := hpar_eq.symm
          rw [rankProfile_cons_parent c_i hpar_eq]
          -- goal: profileLEk k (rp c_i1 u) (rp c_i parent_p ++ [c_i.rank p])
          -- kcut(rp c_i parent_p ++ [c_i.rank p]) = kcut(rp c_i parent_p) (since rank p ≥ k)
          -- So profileLEk k (rp c_i1 u) (rp c_i parent_p) → profileLEk k (rp c_i1 u) (rp c_i parent_p ++ [rank p])
          -- via profileLEk_refl on the kcut level (same kcut)
          -- Need: profileLEk k (rp c_i1 u) (rp c_i parent_p)
          -- This is the recursive case...
          sorry
  -- Step 5: Position monotonicity (p ≤ pos_i → profileLEk)
  have h_pos_mono : profileLEk k (rankProfile c_i p) (rankProfile c_i pos_i) := by
    have h_at_i' : profileAt nba w haccept ms0 hinit htrans i = rankProfile c_i pos_i := h_at_i
    rw [← h_at_i']
    -- Need: profileLEk k (rankProfile c_i p) (profileAt i)
    -- profileAt i = rankProfileOf c_i (ρ i) h_rc_i = rankProfile c_i pos_i
    obtain ⟨q_p, hq_p_mem⟩ := Component.nonempty c_i p
    have hq_p_qt : q_p ∈ c_i.Q_t := by
      rw [Component.Q_t, Set.mem_iUnion]; exact ⟨p, hq_p_mem⟩
    have hidx_q_p : c_i.idxOf q_p = some p := by
      have h : ∃ j : Fin c_i.arity, q_p ∈ c_i.sets j := ⟨p, hq_p_mem⟩
      show (if h : ∃ j : Fin c_i.arity, q_p ∈ c_i.sets j
            then some (Classical.choose h) else none) = some p
      rw [dif_pos h]
      apply congrArg
      exact c_i.idxOf_unique (Classical.choose_spec h) hq_p_mem
    have h_at_q_p : rankProfileOf c_i q_p hq_p_qt = rankProfile c_i p := by
      unfold rankProfileOf; rw [hidx_q_p]
    have h_at_rho : rankProfileOf c_i (ρ i) h_rc_i = rankProfile c_i pos_i := by
      unfold rankProfileOf; rw [hidx_i]
    rw [show profileAt nba w haccept ms0 hinit htrans i = rankProfileOf c_i (ρ i) h_rc_i from rfl]
    rw [h_at_rho]
    have h_mono := profile_monotone c_i k h_rc_i hq_p_qt
      pos_i h_rho_in_pos_i p hq_p_mem hp_le
    rw [h_at_rho, h_at_q_p] at h_mono
    exact h_mono
  -- Step 6: Transitivity
  rw [← h_at_i] at h_pos_mono
  exact profileLEk_trans k h_step_mono h_pos_mono

/-- **hmono: cross-step profile monotonicity (det:1454–1496).**
    For all i ≥ 1, `profileLEk k (profileAt (i+1)) (profileAt i)`.
    Uses `hpool_ge_k` and `hfrozen` to ensure the k-cut is preserved through
    the pipeline (step → prune → normalize). -/
lemma hmono_lemma
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ)
    (hpool_ge_k : ∀ i, k ≤ (macroStateSeq nba ms0 w htrans i).poolSize)
    (hfrozen : ∀ i, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice))
    (hdomrank_ge_k : ∀ i ≥ 1,
      k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank) :
    ∀ i ≥ 1, profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (profileAt nba w haccept ms0 hinit htrans i) := by
  intro i hi
  exact hmono_step nba w haccept ms0 hinit htrans k i
    (hpool_ge_k i) (hfrozen i) (hdomrank_ge_k i hi)

/-- **Soundness (det:1454–1536): if the NBA accepts `w`, the DPA accepts `w`.**

    This theorem assembles the four proof steps:
    1. Profile monotonicity (`hmono`): profiles get lex-smaller at each step.
    2. Profile stabilization (`profileAt_stabilizes`): k-cuts stabilize after `i₀`.
    3. Last rank ≥ k (`step3_4_combined`): after stabilization, the last rank
       in the k-cut is ≥ k (the rank is "active").
    4. Conclusion (`soundness_conclusion`): rank `k` is active i.o. and never
       red → priority `2k` is the smallest i.o. priority → DPA accepts.

    `hmono` is discharged from `hmono_lemma` using `hpool_ge_k` and `hfrozen`.
    `hbounded` is discharged automatically by `profileAt_hbounded`.
    The remaining step is fully proven except the priority bridge. -/
theorem soundness (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ)
    (hdomrank_ge_k : ∀ i ≥ 1,
      k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank)
    (hpool_ge_k : ∀ i,
      k ≤ (macroStateSeq nba ms0 w htrans i).poolSize)
    (hfrozen : ∀ i, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice)) :
    -- The smallest infinitely-often priority is even.
    ∃ m, (∀ j, ∃ i ≥ j,
      (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).priority = m) ∧
      Even m ∧
      ∀ m' < m, ∃ i₀, ∀ i ≥ i₀,
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).priority ≠ m' := by
  -- Discharge hmono via hmono_lemma (from hpool_ge_k + hfrozen + hdomrank_ge_k),
  -- restricted to `i ≥ 1` (domRank ≥ k is only given for `i ≥ 1`).
  have hmono := hmono_lemma nba w haccept ms0 hinit htrans k hpool_ge_k hfrozen
    hdomrank_ge_k
  -- Discharge hbounded automatically via profileAt_hbounded.
  obtain ⟨bound, hbounded⟩ := profileAt_hbounded nba w haccept ms0 hinit htrans k
  -- Step 2: Profile stabilization → ∃ i₀, profiles k-cut stable for i ≥ i₀.
  -- Apply `profile_stabilizes` to the shifted sequence `fun i => profileAt (i+1)`:
  -- monotonicity for the shifted sequence is `hmono (i+1)`, which holds since
  -- `i + 1 ≥ 1`.
  obtain ⟨i₀_shift, hstable_shift⟩ :=
    profile_stabilizes (fun i => profileAt nba w haccept ms0 hinit htrans (i + 1))
      k bound (fun i => hmono (i + 1) (Nat.le_add_left 1 i))
      (fun i => hbounded (i + 1))
  -- Shift back: stability from `i₀_shift + 1` onward.
  set i₀ := max (i₀_shift + 1) 1
  have hi₀_pos : 1 ≤ i₀ := Nat.le_max_right (i₀_shift + 1) 1
  have hstable : ∀ i ≥ i₀,
      profileEqk k (profileAt nba w haccept ms0 hinit htrans i)
                 (profileAt nba w haccept ms0 hinit htrans (i + 1)) := by
    intro i hi
    have hi_ge : i₀_shift + 1 ≤ i := le_trans (Nat.le_max_left _ _) hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi_ge
    have h := hstable_shift (i₀_shift + j) (Nat.le_add_right _ _)
    rw [show i₀_shift + 1 + j = i₀_shift + j + 1 from by omega]
    exact h
  -- Step 3+4: After stabilization, kcutLast k (profileAt i) ≥ k for i ≥ i₀.
  have h_step3_4 := step3_4_combined nba w haccept ms0 hinit htrans k i₀
    hstable (fun i hi => hmono i (le_trans hi₀_pos hi)) hi₀_pos
    (fun i hi => hdomrank_ge_k i (by omega : 1 ≤ i))
    (fun i hi => hpool_ge_k i)
    (fun i hi => hfrozen i)
  -- Step 4 (green i.o.): rank k is active i.o. → priority 2k i.o.
  -- From h_step3_4: kcutLast ≥ k → k is active.
  -- From C1 + accepting run: k is visited i.o. → priority 2k appears i.o.
  -- Bridge: hgreen_io (no priority < 2k after i₀) + hgreen (priority 2k i.o.)
  -- → soundness_conclusion.

  -- The priority sequence.
  let priority := fun i => (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).priority

  -- hgreen_io: after i₀, if priority ≠ 2k then priority > 2k.
  -- Since domRank ≥ k (from hdomrank_ge_k) and k is never red (Step 4),
  -- priority ≥ 2k after i₀. The only way priority < 2k is priority = 2k-1
  -- (red, domRank = k), which is ruled out by k being active (h_step3_4).
  have hgreen_io : ∃ i₀', ∀ i ≥ i₀', priority i ≠ 2 * k → priority i > 2 * k := by
    refine ⟨i₀, fun i hi hne => ?_⟩
    let ps_i := step nba (macroStateSeq nba ms0 w htrans i).comp (w i)
    have hdom : k ≤ (prune ps_i).domRank :=
      hdomrank_ge_k i (by omega : 1 ≤ i)
    by_cases hdom_eq : (prune ps_i).domRank = k
    · -- domRank = k. If green: priority = 2*k (contradicts hne). If red: k-never-red.
      by_cases hgreen : (prune ps_i).domRank ∈ (prune ps_i).green
      · -- Green: priority = 2*k, contradicting hne
        exfalso
        have hprio : priority i = 2 * k := by
          unfold priority
          rw [priority_eq_2_domRank_of_green ps_i hgreen, hdom_eq]
        exact hne hprio
      · -- Red: priority = 2*k - 1. k-never-red argument needed.
        -- k is red → k ∉ slice → run-state affected → kcut changes → contradicts stability
        sorry
    · -- domRank > k: priority ≥ 2*domRank - 1 ≥ 2*(k+1) - 1 = 2*k + 1 > 2*k
      have hdom_gt : k < (prune ps_i).domRank := by omega
      have hprio_lb : 2 * (prune ps_i).domRank - 1 ≤ (prune ps_i).priority :=
        priority_ge_2_domRank_minus_1 ps_i
      rw [show priority i = (prune ps_i).priority from rfl] at hne ⊢
      omega

  -- hgreen: priority 2k appears infinitely often.
  -- From C1: the accepting run visits left children infinitely often.
  -- Each left-child visit creates a fresh rank poolSize + m.
  -- After normalize, this rank gets a dense rank. With hfrozen, the dense
  -- rank is ≥ k. If the right child is empty, the left child's rank is green
  -- (in ranksAtEmpty), and domRank ≤ this rank. If domRank = k and green,
  -- priority = 2k. This happens infinitely often.
  have hgreen : ∀ j, ∃ i ≥ j, priority i = 2 * k := by
    -- C1: accepting run visits left children i.o.
    have h_c1 := accepting_run_visits_leftChild_inf_tree nba w haccept ms0 hinit htrans
    -- At each left-child visit j: ρ(j+1) ∈ leftChild(c_j, m, w_j).
    -- Left child is non-empty (ρ(j+1) witness). Fresh rank = poolSize + m ≥ k.
    -- After prune: entry survives (nonempty_entry_survives_prune).
    -- After normalize: dense rank ≥ k (normalize_dense_rank_ge_of_frozen + hfrozen).
    -- By stability: kcut constant → run-state's rank in kcut unchanged.
    -- If right child empty: consolidated rank in ranksAtEmpty → green.
    -- domRank ≤ green rank = k (consolidated) and domRank ≥ k → domRank = k.
    -- priority = 2*domRank = 2*k.
    -- If right child non-empty: fresh rank ≥ poolSize. After normalize, dense
    -- rank ≥ k. If > k: kcut changes (contradicts stability). If = k:
    -- rank = k is in slice. Need to show green → priority 2k.
    -- This requires the Case 2 argument from step3_4_combined applied i.o.
    intro j
    -- Get a left-child visit at i ≥ max(j, i₀)
    obtain ⟨i, hi_ge_j, hi_ge_N, hi_visit⟩ :=
      (Filter.frequently_atTop.mp h_c1) (max j i₀)
    refine ⟨i, by omega, ?_⟩
    -- At this visit: ρ(i+1) ∈ leftChild(c_i, m, w_i) for some m.
    -- The left child is non-empty, survives prune, gets dense rank ≥ k.
    -- By stability + h_step3_4: kcutLast ≥ k and kcut constant.
    -- The green argument: if right child empty → consolidated rank green
    -- → domRank = k → priority = 2k.
    -- If right child non-empty → fresh rank, dense rank ≥ k.
    -- If dense rank > k → kcut changes (contradicts stability).
    -- So dense rank = k → domRank ≤ k (if green) → priority 2k.
    -- Or domRank > k → priority > 2k (but need = 2k case).
    -- The full argument requires the Step 4 k-never-red + green-i.o. proof.
    sorry

  exact soundness_conclusion priority k hgreen_io hgreen

end LeanNbadet.Determinize.Soundness
