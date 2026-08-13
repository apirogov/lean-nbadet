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

/-- **hmono Gap 1: normalize monotonicity.** If two components share the same
    arity, have the same parent structure, and the second's ranks are pointwise
    ≤ the first's, then the second's rankProfile is profileLEk k ≤ the first's.

    This is the key lemma for the normalize step: `normalize` produces dense
    ranks ≤ original ranks (normalize_dense_rank_le) and preserves the parent
    tree (preSliceToComponent_normalize_parent_eq). -/
lemma normalize_profile_le {poolSize : ℕ} (c_orig c_norm : Component Q poolSize)
    (h_arity : c_orig.arity = c_norm.arity)
    (h_rank_le : ∀ i : Fin c_orig.arity,
      (c_norm.rank (i.cast h_arity) : ℕ) ≤ (c_orig.rank i : ℕ))
    (h_parent : ∀ i : Fin c_orig.arity,
      c_norm.parent (i.cast h_arity) = Option.map (Fin.cast h_arity) (c_orig.parent i))
    (k : ℕ) (i : Fin c_orig.arity) :
    profileLEk k (rankProfile c_norm (i.cast h_arity)) (rankProfile c_orig i) := by
  -- walkUp follows the same parent chain in both (h_parent), with ≤ ranks (h_rank_le).
  -- By induction on fuel: same length + pointwise ≤ → profileLEk of reversed.
  -- The induction is straightforward but requires careful Fin.cast handling.
  sorry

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

/-- The macro-state sequence: `c₀ = initialComponent`, `c_{i+1} = transition`.

    Thesis (det:1429–1430): "Take the run of B on w and consider its sequence
    of ranked slices s₀, s₁, … with sᵢ = (αᵢ, tᵢ)."

    The macro-state's arity changes at each step (prune may drop entries),
    so we use `∃ n, Component Q n` to package the component with its pool size. -/
structure MacroStateAt (Q : Type*) where
  poolSize : ℕ
  comp : Component Q poolSize

/-- The transition produces a new macro-state (with possibly different poolSize). -/
noncomputable def macroTransition_broken (nba : NA.Buchi Q Symbol)
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize_broken (prune (step nba ms.comp x)).slice).length) :
    MacroStateAt Q :=
  ⟨(normalize_broken (prune (step nba ms.comp x)).slice).length,
   msComponentTransition_broken nba ms.comp x hpos⟩

/-- The macro-state sequence as a function `ℕ → MacroStateAt Q`.
    Thesis (det:1429–1430). -/
noncomputable def macroStateSeq_broken (nba : NA.Buchi Q Symbol)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length) :
    ℕ → MacroStateAt Q
  | 0 => ms0
  | n + 1 =>
    let prev := macroStateSeq_broken nba ms0 w htrans n
    macroTransition_broken nba prev (w n) (htrans n prev)

/-- The macro-state sequence satisfies: `c_{n+1}` is obtained from `c_n` by
    the transition function. -/
lemma macroStateSeq_broken_succ (nba : NA.Buchi Q Symbol)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) :
    macroStateSeq_broken nba ms0 w htrans (n + 1) =
    macroTransition_broken nba (macroStateSeq_broken nba ms0 w htrans n) (w n)
      (htrans n (macroStateSeq_broken nba ms0 w htrans n)) := by
  simp only [macroStateSeq_broken, macroTransition_broken]

/-! ## Tree-preserving macro-state sequence (R4 foundation) -/

/-- Tree-preserving `macroTransition` (R4): like `macroTransition_broken` but uses
    `msComponentTransition_broken` (normalize_broken + preSliceToComponent_normalize),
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
-- Helper bridge: `Component.Q_t` for a preSliceToComponent_broken-built `Component`
-- equals `⋃ e ∈ ps, e.s`.
private lemma preSliceToComponent_broken_Q_t_eq
    {Q : Type*} (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    (preSliceToComponent_broken ps hpos hne hdj).Q_t = ⋃ e ∈ ps, (e : PreEntry Q).s := by
  ext q
  simp only [Component.Q_t, Set.mem_iUnion]
  constructor
  · intro ⟨i, hi⟩
    exact ⟨ps.get i, List.get_mem ps i, hi⟩
  · intro ⟨e, he_mem, hq⟩
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he_mem
    refine ⟨⟨i, hi⟩, ?_⟩
    subst hi_eq
    exact hq

/-- **Tree-model `Q_t` bridge (R5):** `preSliceToComponent_normalize`'s `Q_t`
    equals `⋃ e ∈ normalize_broken ps, e.s` — same pattern as the flat
    `preSliceToComponent_broken_Q_t_eq` but for the tree-preserving component. -/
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

theorem run_containment_broken
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length) :
    ∀ i, (acceptingRun nba w haccept) i ∈
        (macroStateSeq_broken nba ms0 w htrans i).comp.Q_t := by
  intro i
  induction i with
  | zero => exact hinit
  | succ i' ih =>
    -- ρ_{i'} ∈ Q_{c_{i'}} (IH)
    -- Tr(ρ_{i'}, w_{i'}, ρ_{i'+1}) (from acceptingRun_trans)
    -- Need: ρ_{i'+1} ∈ Q_{c_{i'+1}}
    let ρ := acceptingRun nba w haccept
    let c := macroStateSeq_broken nba ms0 w htrans
    have h_tr := acceptingRun_trans nba w haccept i'
    -- ρ_{i'+1} ∈ setImage(Q_{c_{i'}}, w_{i'}) by the transition relation.
    -- (q ∈ Q_t, Tr(q, w, q') → q' ∈ setImage(Q_t, w))
    have h_qt := ih
    have h_img : ρ (i' + 1) ∈ nba.setImage (c i').comp.Q_t (w i') := by
      rw [LTS.mem_setImage]
      exact ⟨ρ i', h_qt, h_tr⟩
    -- By reducedSucc_union_eq_image: ∪_j Δ_t(S_j) = setImage(Q_t).
    have h_eq : (⋃ j : Fin (c i').comp.arity, reducedSucc nba (c i').comp j (w i'))
              = nba.setImage (c i').comp.Q_t (w i') :=
      reducedSucc_union_eq_image nba (c i').comp (w i')
    rw [← h_eq] at h_img
    simp only [Set.mem_iUnion] at h_img
    obtain ⟨k, hk_reduced⟩ := h_img
    -- ρ_{i'+1} ∈ reducedSucc(S_k).
    -- reducedSucc(S_k) = leftChild(S_k) ∪ rightChild(S_k) (since ∩F + \F = F).
    -- So ρ_{i'+1} is in either the left or right child of position k in the
    -- step output. Both children are entries in the pre-slice.
    -- Key: the step output contains these children, and prune keeps non-empty
    -- entries. Since ρ_{i'+1} is in the child set, the child set is non-empty
    -- (ρ_{i'+1} is a witness), so it survives prune. After merge (identity)
    -- and normalize_broken (reorders + reranks, sets preserved), ρ_{i'+1} is in some
    -- set of c_{i'+1}.
    -- This is the pipeline membership preservation chain:
    --   step covers reducedSucc → child set non-empty → survives prune →
    --   merge = id → normalize_broken preserves sets → ρ_{i'+1} ∈ Q_{c_{i'+1}}
    -- Step 1: ρ_{i'+1} ∈ ⋃ e ∈ step(c_{i'}, w_{i'}), e.s (via step_covers_reducedSucc).
    have h_step : ρ (i' + 1) ∈ ⋃ e ∈ step nba (c i').comp (w i'), (e : PreEntry Q).s := by
      have h := step_covers_reducedSucc nba (c i').comp (w i')
      have h_in_A : ρ (i' + 1) ∈ ⋃ k : Fin (c i').comp.arity, reducedSucc nba (c i').comp k (w i') := by
        simp only [Set.mem_iUnion]
        exact ⟨k, hk_reduced⟩
      exact h h_in_A
    -- Step 2: ρ_{i'+1} ∈ ⋃ e ∈ (prune (step ...)).slice, e.s (via prune_preserves_union).
    have h_prune : ρ (i' + 1) ∈ ⋃ e ∈ (prune (step nba (c i').comp (w i'))).slice,
        (e : PreEntry Q).s :=
      prune_preserves_union (step nba (c i').comp (w i')) h_step
    -- Step 3: ρ_{i'+1} ∈ ⋃ e ∈ normalize_broken (prune (step ...)).slice, e.s
    -- (via normalize_broken_preserves_union; merge = id, so normalize_broken(prune) directly).
    have h_norm : ρ (i' + 1) ∈ ⋃ e ∈ normalize_broken (prune (step nba (c i').comp (w i'))).slice,
        (e : PreEntry Q).s := by
      have h_merge : (merge (prune (step nba (c i').comp (w i'))).slice) =
          (prune (step nba (c i').comp (w i'))).slice := rfl
      rw [← h_merge]
      exact @normalize_broken_preserves_union _ _ 0 _ h_prune
    -- Step 4: this union equals Q_{c_{i'+1}} because
    -- c_{i'+1} = macroTransition_broken(c_{i'}, w_{i'}, hpos) and macroTransition_broken builds
    -- its Component via preSliceToComponent_broken over `normalize_broken (prune (step ...)).slice`.
    -- Unfold macroTransition_broken → msComponentTransition_broken, then preSliceToComponent_broken_Q_t_eq.
    have h_succ : macroStateSeq_broken nba ms0 w htrans (i' + 1) =
        macroTransition_broken nba (macroStateSeq_broken nba ms0 w htrans i') (w i')
          (htrans i' (macroStateSeq_broken nba ms0 w htrans i')) :=
      macroStateSeq_broken_succ _ _ _ _ _
    rw [h_succ]
    -- Now goal: ρ (i'+1) ∈ (macroTransition_broken nba (c i') (w i') hpos).comp.Q_t
    -- where macroTransition_broken unfolds to msComponentTransition_broken.
    -- msComponentTransitions `let`-bindings include `ns = normalize_broken mg`
    -- where `mg = merge pr.slice = pr.slice` (definitionally, since `merge = id`).
    -- So `.comp = preSliceToComponent_broken ns hpos hne hdj`, and `Q_t = ⋃ e ∈ ns, e.s`.
    -- We want: `(preSliceToComponent_broken ns ...).Q_t = ⋃ e ∈ ns, e.s` via preSliceToComponent_broken_Q_t_eq.
    have h_eq_Q_t : (macroTransition_broken nba (c i') (w i') (htrans i' (c i'))).comp.Q_t =
        ⋃ e ∈ normalize_broken (prune (step nba (c i').comp (w i'))).slice, (e : PreEntry Q).s := by
      show (preSliceToComponent_broken
        (normalize_broken (merge (prune (step nba (c i').comp (w i'))).slice)) _ _ _).Q_t =
        ⋃ e ∈ normalize_broken (prune (step nba (c i').comp (w i'))).slice, (e : PreEntry Q).s
      rw [preSliceToComponent_broken_Q_t_eq]
      rfl
    rw [h_eq_Q_t]
    exact h_norm

/-- **Tree-model run-containment (R5):** the accepting run's state `ρ_i` is in
    `(macroStateSeq n).comp.Q_t` for all `i`. Same 4-step pipeline as the flat
    `run_containment_broken`, but using `normalize_preserves_union` (R1) instead of
    `normalize_broken_preserves_union`, and `preSliceToComponent_normalize_Q_t_eq`
    for the `Q_t` bridge. No `merge = id` needed — `normalize_broken` doesn't use merge. -/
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

/-- After `preSliceToComponent_broken`, `rankProfile c i = [i]` (single element),
    since `parent = none` for all positions (rank = id, no parent chain). -/
/- OBSOLETE (flat-model, FALSE after tree-refactor): see PLAN.md. Remove in R6. -/
lemma preSliceToComponent_broken_rankProfile_singleton (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (i : Fin ps.length) :
    rankProfile (preSliceToComponent_broken ps hpos hne hdj) i = [i] := by
  have hpar := preSliceToComponent_broken_parent_none ps hpos hne hdj i
  simp only [rankProfile]
  have hpos' : 0 < (preSliceToComponent_broken ps hpos hne hdj).arity := hpos
  cases h : (preSliceToComponent_broken ps hpos hne hdj).arity with
  | zero => exact absurd hpos' (by rw [h]; simp)
  | succ n =>
    simp only [walkUp, hpar, List.reverse_cons, List.reverse_nil]
    rfl

/-- The rank-profile of the tracked run-state at time `n` (det:1432, 1454).

    This is the bridge between the run-tracking infrastructure
    (`acceptingRun`, `macroStateSeq_broken`, `run_containment_broken`) and the rank-profile
    ordering theory (`profileLT`, `profileLEk`, `kcut`) used in `profile_monotone`
    and `profile_stabilizes`.

    *Thesis (det:1432):* `p_i := rp_{c_i}(ρ_i)` — the rank-profile of ρ's
    current state in the current macro-state's component.

    *Implementation note:* `poolSize` is implicit in `rankProfileOf` and varies
    per transition (since `macroTransition_broken` may change the component arity);
    `profileAt_broken` projects to `List ℕ` to give a uniform type `ℕ → List ℕ` across
    all time steps. -/
noncomputable def profileAt_broken
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) : List ℕ :=
  rankProfileOf (macroStateSeq_broken nba ms0 w htrans n).comp
    (acceptingRun nba w haccept n)
    (run_containment_broken nba w haccept ms0 hinit htrans n)

/-- **Tree-model `profileAt` (R5):** the rank-profile of the tracked run-state
    at time `n` along the tree-preserving `macroStateSeq`. Same as `profileAt_broken`
    but using `macroStateSeq` and `run_containment`. Unlike the flat
    `profileAt_broken` (which is always a singleton `[p]` after step 1), `profileAt`
    can be a multi-element list (the rank-tree path from root to the run-state's
    position) — the structure the thesis's `hmono` argument requires. -/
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

/-- After a pipeline step (n ≥ 1), `rank = id`: `(macroStateSeq_broken n).comp.rank i = i`.
    This is `rfl` after unfolding `macroStateSeq_broken (m+1) → macroTransition_broken →
    msComponentTransition_broken → preSliceToComponent_broken` (all defeq). -/
/- OBSOLETE (flat-model, FALSE after tree-refactor): see PLAN.md. Remove in R6. -/
lemma macroStateSeq_broken_rank_eq_val {nba : NA.Buchi Q Symbol} [Fintype Q]
    {w : Cslib.ωSequence Symbol}
    {ms0 : MacroStateAt Q}
    {htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length}
    {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (macroStateSeq_broken nba ms0 w htrans n).comp.arity) :
    ((macroStateSeq_broken nba ms0 w htrans n).comp.rank i : ℕ) = (i : ℕ) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst hm
  rfl

/-- After a pipeline step (n ≥ 1), `parent i = none` for all `i`
    (since `rank = id`, no `j > i` has `rank j < rank i = i`). -/
/- OBSOLETE (flat-model, FALSE after tree-refactor): see PLAN.md. Remove in R6. -/
lemma macroStateSeq_broken_parent_none {nba : NA.Buchi Q Symbol} [Fintype Q]
    {w : Cslib.ωSequence Symbol}
    {ms0 : MacroStateAt Q}
    {htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length}
    {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (macroStateSeq_broken nba ms0 w htrans n).comp.arity) :
    (macroStateSeq_broken nba ms0 w htrans n).comp.parent i = none := by
  show (if h : ∃ j, _ then _ else _) = none
  split
  · next h =>
    obtain ⟨j, hj_gt, hj_rank_lt, _⟩ := h
    have hrank_j : ((macroStateSeq_broken nba ms0 w htrans n).comp.rank j : ℕ) = (j : ℕ) :=
      macroStateSeq_broken_rank_eq_val hn j
    have hrank_i : ((macroStateSeq_broken nba ms0 w htrans n).comp.rank i : ℕ) = (i : ℕ) :=
      macroStateSeq_broken_rank_eq_val hn i
    have hk_rank_lt_nat := Fin.lt_def.mp hj_rank_lt
    rw [hrank_j, hrank_i] at hk_rank_lt_nat
    exact absurd (Nat.lt_trans hk_rank_lt_nat hj_gt) (Nat.lt_irrefl _)
  · rfl

/-- **`hsingleton` derivation:** For `n ≥ 1`, `profileAt_broken n = [p]` for some `p`
    (profiles are singletons after pipeline steps, since `rank = id` →
    `parent = none` → `rankProfile = [position]`). -/
/- OBSOLETE (flat-model, FALSE after tree-refactor): see PLAN.md. Remove in R6. -/
lemma profileAt_broken_singleton {nba : NA.Buchi Q Symbol} [Fintype Q]
    {w : Cslib.ωSequence Symbol} {haccept : ωAcceptor.Accepts nba w}
    {ms0 : MacroStateAt Q} {hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t}
    {htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length}
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, profileAt_broken nba w haccept ms0 hinit htrans n = [p] := by
  have h_rc := run_containment_broken nba w haccept ms0 hinit htrans n
  have h_ex : ∃ i : Fin (macroStateSeq_broken nba ms0 w htrans n).comp.arity,
      (acceptingRun nba w haccept n) ∈ (macroStateSeq_broken nba ms0 w htrans n).comp.sets i := by
    have h_qt := h_rc
    rw [Component.Q_t] at h_qt
    simp only [Set.mem_iUnion] at h_qt
    obtain ⟨i, hi⟩ := h_qt
    exact ⟨i, hi⟩
  let i : Fin (macroStateSeq_broken nba ms0 w htrans n).comp.arity := Classical.choose h_ex
  refine ⟨i.val, ?_⟩
  have h_idxOf : (macroStateSeq_broken nba ms0 w htrans n).comp.idxOf
      (acceptingRun nba w haccept n) = some i := by
    rw [Component.idxOf, dif_pos h_ex]
  show rankProfileOf (macroStateSeq_broken nba ms0 w htrans n).comp
      (acceptingRun nba w haccept n) h_rc = [i.val]
  rw [rankProfileOf, h_idxOf]
  have hpos : 0 < (macroStateSeq_broken nba ms0 w htrans n).comp.arity :=
    (macroStateSeq_broken nba ms0 w htrans n).comp.arity_pos
  have hpar := macroStateSeq_broken_parent_none hn i
  have h_arity_eq : (macroStateSeq_broken nba ms0 w htrans n).comp.arity =
      (macroStateSeq_broken nba ms0 w htrans n).comp.arity - 1 + 1 := by omega
  have hrank : ((macroStateSeq_broken nba ms0 w htrans n).comp.rank i : ℕ) = (i : ℕ) :=
    macroStateSeq_broken_rank_eq_val hn i
  simp only [rankProfile]
  have h_walkUp : walkUp (macroStateSeq_broken nba ms0 w htrans n).comp
      ((macroStateSeq_broken nba ms0 w htrans n).comp.arity - 1 + 1)
      i = [((macroStateSeq_broken nba ms0 w htrans n).comp.rank i : ℕ)] := by
    rw [h_arity_eq, walkUp_succ, hpar]
  have h_walkUp2 : walkUp (macroStateSeq_broken nba ms0 w htrans n).comp
      (macroStateSeq_broken nba ms0 w htrans n).comp.arity i =
      walkUp (macroStateSeq_broken nba ms0 w htrans n).comp
      ((macroStateSeq_broken nba ms0 w htrans n).comp.arity - 1 + 1) i := by
    exact @Eq.subst ℕ (fun x =>
      walkUp (macroStateSeq_broken nba ms0 w htrans n).comp x i =
      walkUp (macroStateSeq_broken nba ms0 w htrans n).comp
        ((macroStateSeq_broken nba ms0 w htrans n).comp.arity - 1 + 1) i)
      _ _ h_arity_eq.symm rfl
  rw [h_walkUp2, h_walkUp, List.reverse_singleton, hrank]

/-- **Position of the tracked run-state (hmono "current-position" half):** For
    `n ≥ 1`, if `ρ_n` sits at position `p` of `c_n` (i.e.
    `(c_n).idxOf (ρ_n) = some p`), then `kcutLast k (profileAt_broken n) = (p : ℕ)`.

    This strengthens `profileAt_broken_singleton` (which only gives `∃ p, profileAt_broken n = [p]`)
    by pinning the singleton's element to the *specific* position `p` supplied by
    `idxOf`. It is the "current position" half of cross-component monotonicity
    (`hmono`): combined with the succ-position bound (right/left-child sorted
    index `≤ p`), it yields `kcutLast k (profileAt_broken (n+1)) ≤ kcutLast k (profileAt_broken n)`.

    Proof mirrors `profileAt_broken_singleton`: `idxOf = some p` → `rankProfileOf` reduces to
    `rankProfile c p` → `(walkUp c arity p).reverse` → `walkUp_succ` + `parent = none`
    (from `rank = id`) → `[rank p]` → `rank = id` → `[p]` → `kcutLast_singleton`. -/
/- OBSOLETE (flat-model hmono engine, pre-refactor): see PLAN.md. Do not extend. -/
lemma kcutLast_profileAt_broken_eq_of_idxOf {nba : NA.Buchi Q Symbol} [Fintype Q]
    {w : Cslib.ωSequence Symbol} {haccept : ωAcceptor.Accepts nba w}
    {ms0 : MacroStateAt Q} {hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t}
    {htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length}
    (k : ℕ) (n : ℕ) (hn : 1 ≤ n)
    (p : Fin (macroStateSeq_broken nba ms0 w htrans n).comp.arity)
    (hidx : (macroStateSeq_broken nba ms0 w htrans n).comp.idxOf
        (acceptingRun nba w haccept n) = some p) :
    kcutLast k (profileAt_broken nba w haccept ms0 hinit htrans n) = (p : ℕ) := by
  have h_rc := run_containment_broken nba w haccept ms0 hinit htrans n
  show kcutLast k (rankProfileOf (macroStateSeq_broken nba ms0 w htrans n).comp
      (acceptingRun nba w haccept n) h_rc) = (p : ℕ)
  rw [rankProfileOf, hidx]
  show kcutLast k (rankProfile (macroStateSeq_broken nba ms0 w htrans n).comp p) = (p : ℕ)
  have hpos : 0 < (macroStateSeq_broken nba ms0 w htrans n).comp.arity :=
    (macroStateSeq_broken nba ms0 w htrans n).comp.arity_pos
  have hpar : (macroStateSeq_broken nba ms0 w htrans n).comp.parent p = none :=
    macroStateSeq_broken_parent_none hn p
  have h_arity_eq : (macroStateSeq_broken nba ms0 w htrans n).comp.arity =
      (macroStateSeq_broken nba ms0 w htrans n).comp.arity - 1 + 1 := by omega
  have hrank : ((macroStateSeq_broken nba ms0 w htrans n).comp.rank p : ℕ) = (p : ℕ) :=
    macroStateSeq_broken_rank_eq_val hn p
  simp only [rankProfile]
  have h_walkUp : walkUp (macroStateSeq_broken nba ms0 w htrans n).comp
      ((macroStateSeq_broken nba ms0 w htrans n).comp.arity - 1 + 1) p =
      [((macroStateSeq_broken nba ms0 w htrans n).comp.rank p : ℕ)] := by
    rw [h_arity_eq, walkUp_succ, hpar]
  have h_walkUp2 : walkUp (macroStateSeq_broken nba ms0 w htrans n).comp
      (macroStateSeq_broken nba ms0 w htrans n).comp.arity p =
      walkUp (macroStateSeq_broken nba ms0 w htrans n).comp
        ((macroStateSeq_broken nba ms0 w htrans n).comp.arity - 1 + 1) p := by
    exact @Eq.subst ℕ (fun x =>
      walkUp (macroStateSeq_broken nba ms0 w htrans n).comp x p =
      walkUp (macroStateSeq_broken nba ms0 w htrans n).comp
        ((macroStateSeq_broken nba ms0 w htrans n).comp.arity - 1 + 1) p)
      _ _ h_arity_eq.symm rfl
  rw [h_walkUp2, h_walkUp, List.reverse_singleton, hrank]
  exact kcutLast_singleton k (p : ℕ)

/-- **Position-tracking ([P2-e], "succ-position" half of `hmono`):** If a surviving
    entry `e_surv` sits at sorted index `idx` of the pruned step slice
    (`sorted[idx] = e_surv` for `sorted = (prune (step c_j w_j)).slice.mergeSort
    (·.r ≤ ·.r)`), and `ρ_{j+1} ∈ e_surv.s`, then `kcutLast k (profileAt_broken (j+1)) = idx`.

    Chain: `sorted[idx]=e_surv` → `(normalize_broken prune_j.slice)[idx].s = e_surv.s`
    (via `mapIdx`) → `c_{j+1}.sets ⟨idx⟩ = e_surv.s` (unfold `macroTransition_broken`/
    `msComponentTransition_broken`/`preSliceToComponent_broken`, defeq) → `ρ_{j+1} ∈ c_{j+1}.sets
    ⟨idx⟩` → `idxOf = some ⟨idx⟩` (via `idxOf_unique`) → `kcutLast k (profileAt_broken
    (j+1)) = idx` (via `kcutLast_profileAt_broken_eq_of_idxOf`).

    This extracts the position-tracking chain inlined in `step3_4_combined` into a
    reusable form. Combined with `rightChild_sorted_index_le` /
    `leftChild_sorted_index_le_of_empty_right` (which give `idx ≤ p`), it yields the
    `hmono` succ-position bound `kcutLast k (profileAt_broken (j+1)) ≤ (p : ℕ)`. -/
/- OBSOLETE (flat-model hmono engine, pre-refactor): see PLAN.md. Do not extend. -/
lemma profileAt_broken_succ_eq_sortedIndex {nba : NA.Buchi Q Symbol} [Fintype Q]
    {w : Cslib.ωSequence Symbol} {haccept : ωAcceptor.Accepts nba w}
    {ms0 : MacroStateAt Q} {hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t}
    {htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length}
    (k : ℕ) (j : ℕ) (e_surv : PreEntry Q) (idx : ℕ)
    (hidx_len : idx <
      ((prune (step nba (macroStateSeq_broken nba ms0 w htrans j).comp (w j))).slice.mergeSort
        (fun (a b : PreEntry Q) => a.r ≤ b.r)).length)
    (hidx_eq : ((prune (step nba (macroStateSeq_broken nba ms0 w htrans j).comp (w j))).slice.mergeSort
        (fun (a b : PreEntry Q) => a.r ≤ b.r))[idx]'hidx_len = e_surv)
    (h_rho_in_es : (acceptingRun nba w haccept) (j + 1) ∈ e_surv.s) :
    kcutLast k (profileAt_broken nba w haccept ms0 hinit htrans (j + 1)) = idx := by
  let prune_j := prune (step nba (macroStateSeq_broken nba ms0 w htrans j).comp (w j))
  let sorted := prune_j.slice.mergeSort (fun (a b : PreEntry Q) => a.r ≤ b.r)
  have h_norm_eq_sorted : (normalize_broken prune_j.slice).length = sorted.length := by
    show ((prune_j.slice.mergeSort (fun (a b : PreEntry Q) => a.r ≤ b.r)).mapIdx
      (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, i⟩ : PreEntry Q))).length =
      (prune_j.slice.mergeSort (fun (a b : PreEntry Q) => a.r ≤ b.r)).length
    simp only [List.length_mapIdx]
  have hidx_norm : idx < (normalize_broken prune_j.slice).length :=
    h_norm_eq_sorted.symm ▸ hidx_len
  have h_norm_get_s : ((normalize_broken prune_j.slice).get ⟨idx, hidx_norm⟩).s = e_surv.s := by
    unfold normalize_broken
    show ((List.mapIdx (fun i e => (⟨e.s, i⟩ : PreEntry Q))
      (List.mergeSort prune_j.slice fun a b => decide (a.r ≤ b.r)))[idx]'hidx_norm).s = e_surv.s
    rw [List.getElem_mapIdx, hidx_eq]
  have h_sets : (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.sets
      ⟨idx, hidx_norm⟩ = e_surv.s := by
    have h1 : (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.sets
        ⟨idx, hidx_norm⟩ = ((normalize_broken prune_j.slice).get ⟨idx, hidx_norm⟩).s := by rfl
    rw [h1]; exact h_norm_get_s
  have h_rho_in_sets : (acceptingRun nba w haccept) (j + 1) ∈
      (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.sets ⟨idx, hidx_norm⟩ := by
    rw [h_sets]; exact h_rho_in_es
  let ρ := acceptingRun nba w haccept
  have h_idxOf : (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.idxOf
      (ρ (j + 1)) = some ⟨idx, hidx_norm⟩ := by
    have h_ex : ∃ i : Fin (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity,
        ρ (j + 1) ∈ (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.sets i :=
      ⟨⟨idx, hidx_norm⟩, h_rho_in_sets⟩
    have h_choose_spec := Classical.choose_spec h_ex
    have h_choose_eq : Classical.choose h_ex = ⟨idx, hidx_norm⟩ := by
      apply (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.idxOf_unique
      · exact h_choose_spec
      · exact h_rho_in_sets
    rw [Component.idxOf, dif_pos h_ex, h_choose_eq]
  exact kcutLast_profileAt_broken_eq_of_idxOf k (j + 1) (by omega) ⟨idx, hidx_norm⟩ h_idxOf

/-- **Conclusion of the soundness argument (det:1534–1536).**

    Given:
    - `k` is the smallest dominating rank appearing infinitely often.
    - `k` is green infinitely often (active i.o. + never red after i₀).
    - No rank `< k` is active after `i₀` (so no priority `< 2k` appears i.o.).

    Then: the smallest priority appearing infinitely often is `2k` (even),
    so the DPA accepts.

    This is a PURE ARITHMETIC / LOGICAL fact about green/red/priority — it
    does NOT depend on the pipeline machinery. It is the final assembly of
    Steps 1–4 into the acceptance conclusion. -/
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

/-- **C1: The accepting run visits a left child infinitely often (det:1508–1512).**

    If `ρ k ∈ accept` for infinitely many `k`, then for infinitely many `i`,
    `ρ (i+1)` lies in some `leftChild` of `step(c_i, w_i)`.

    *Proof chain:*
    1. `acceptingRun_inf_accept` → `∃ᶠ k, ρ k ∈ accept`.
    2. `Filter.Frequently` is preserved under shift: `∃ᶠ k, P k → ∃ᶠ i, P (i+1)`.
    3. `run_containment_broken` → `ρ i ∈ (c i).comp.Q_t`.
    4. `acceptingRun_trans` → `Tr(ρ i, w i, ρ (i+1))`.
    5. (3+4) → `ρ (i+1) ∈ setImage(Q_t, w i)` via `LTS.mem_setImage`.
    6. B2 (`accepting_successor_in_some_leftChild`): `ρ (i+1) ∈ accept` + (5) →
       `∃ j, ρ (i+1) ∈ leftChild nba (c i).comp j (w i)`. -/
lemma accepting_run_visits_leftChild_inf
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length) :
    ∃ᶠ i in Filter.atTop,
      ∃ j : Fin (macroStateSeq_broken nba ms0 w htrans i).comp.arity,
        (acceptingRun nba w haccept) (i + 1) ∈
          leftChild nba (macroStateSeq_broken nba ms0 w htrans i).comp j (w i) := by
  let ρ := acceptingRun nba w haccept
  let c := macroStateSeq_broken nba ms0 w htrans
  -- Step 1: ρ visits accept infinitely often.
  have h_inf_accept := acceptingRun_inf_accept nba w haccept
  -- Step 2: shift by 1 — ∃ᶠ k, P k → ∃ᶠ i, P (i+1).
  -- Direct from the definition of Frequently on atTop for ℕ.
  have h_inf_accept_succ : ∃ᶠ i in Filter.atTop, ρ (i + 1) ∈ nba.accept := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk_ge, hk_acc⟩ := (Filter.frequently_atTop.mp h_inf_accept) (N + 1)
    refine ⟨k - 1, ?_, ?_⟩
    · omega
    · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      rw [hk1]; exact hk_acc
  -- Step 3: run_containment_broken gives ρ i ∈ Q_{c i}.
  have h_rc := run_containment_broken nba w haccept ms0 hinit htrans
  -- Step 4: combine at each frequently-met i.
  refine h_inf_accept_succ.mono ?_
  intro i hi_accept
  -- hi_accept : ρ (i+1) ∈ accept
  -- h_rc i : ρ i ∈ (c i).comp.Q_t
  -- acceptingRun_trans : Tr(ρ i, w i, ρ (i+1))
  have h_tr := acceptingRun_trans nba w haccept i
  -- ρ (i+1) ∈ setImage(Q_t, w i)
  have h_img : ρ (i + 1) ∈ nba.setImage (c i).comp.Q_t (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rc i, h_tr⟩
  -- B2: accept + setImage → some leftChild
  exact accepting_successor_in_some_leftChild nba (c i).comp (w i)
    (ρ (i + 1)) hi_accept h_img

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

/-- **Step 3+4 combined: after stabilization, mᵢ ≥ k AND k is never red
    (det:1508–1532).**

    The thesis treats Steps 3 and 4 as one intertwined argument. We formalize
    them as a single lemma to match the thesis structure and because the two
    cases of the proof by contradiction require both profile and priority
    reasoning.

    *Key insight:* After `normalize_broken`, `rank(i) = i`, so `rankProfile c i = [i]`
    (singleton, since `parent = none` for all positions). Hence
    `profileAt_broken n = [position(ρ_n)]` and `kcutLast k (profileAt_broken n) = position(ρ_n)`.

    *Proof by contradiction (det:1508–1532):*
    Assume `position(ρ_i) = p < k` for some `i ≥ i₀`.

    **Stability** (profileEqk): `position(ρ_j) = p` for all `j ≥ i`.
    **Monotonicity** (profileLEk): `position(ρ_{j+1}) ≤ position(ρ_j) = p`.
    **C1**: `∃ᶠ j ≥ i, ρ_{j+1} ∈ leftChild(c_j, m_j, w_j)` for some `m_j`.

    At each left-child visit, `ρ_{j+1}` enters a left child with fresh rank
    `poolSize + m_j ≥ poolSize`. The left child is non-empty (witness: `ρ_{j+1}`).

    **Case 1 — right child non-empty (det:1513–1514):**
    Left child keeps fresh rank `poolSize + m_j ≥ poolSize`. After normalize_broken,
    it sorts AFTER all entries with rank `< poolSize` (all right children).
    Since `ρ_j` was at position `p < poolSize`, at least `p+1` entries sort
    before the left child → `position(ρ_{j+1}) ≥ p+1 > p`.
    This **contradicts monotonicity** (`position(ρ_{j+1}) ≤ p`).
    ∴ Case 1 cannot occur.

    **Case 2 — right child empty (det:1515–1516):**
    Left child inherits right child's rank `p` through consolidation
    (`min(poolSize + m_j, p) = p`). Position stays at `p`.
    The set at position `p` is now `leftChild(c_j, m_j, w_j)` (non-empty,
    accepting). Rank `p` is in `ranksAtEmpty` (right child was empty) AND in
    `img(α̃)` (left child survived with consolidated rank `p`).
    ∴ `p ∈ G` (green) and `p < k` → priority `2p < 2k` appears.
    This **contradicts Step 4**: `k` is the minimal dominating rank, so no
    priority `< 2k` should appear after stabilization.

    Both cases contradict, so `p ≥ k`. ∎

    *Formalization status:* **FULLY PROVEN** ✅. All four cases closed:
    - Case A (`r ∈ ranksAtEmpty`), `r < k`: green → `hno_green_below_k` contradiction
    - Case A, `r ≥ k`: `hpos_ge_k` → position `≥ k > p` → stability contradiction
    - Case B (`r` from non-empty entry), `r < k`: `consolidated_lt_original_in_ranksAtEmpty`
      → `r ∈ ranksAtEmpty` → green → `hno_green_below_k` contradiction
    - Case B, `r ≥ k`: `hpos_ge_k` → position `≥ k > p` → stability contradiction
    Key plumbing lemmas: `consolidated_rank_tracking`, `consolidated_lt_original_in_ranksAtEmpty`,
    `green_iff_in_slice_and_ranksAtEmpty`, `List.minD_cons_le/neq_mem`. -/
lemma step3_4_combined_broken
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize_broken (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i₀ : ℕ)
    (hstable : ∀ i ≥ i₀,
      profileEqk k (profileAt_broken nba w haccept ms0 hinit htrans i)
                  (profileAt_broken nba w haccept ms0 hinit htrans (i + 1)))
    (hmono : ∀ i ≥ i₀,
      profileLEk k (profileAt_broken nba w haccept ms0 hinit htrans (i + 1))
                   (profileAt_broken nba w haccept ms0 hinit htrans i))
    (hsingleton : ∀ i ≥ 1, ∃ p : ℕ,
      profileAt_broken nba w haccept ms0 hinit htrans i = [p])
    (hi₀_pos : 1 ≤ i₀)
    (hdomrank_ge_k : ∀ i ≥ i₀,
      k ≤ (prune (step nba (macroStateSeq_broken nba ms0 w htrans i).comp (w i))).domRank)
    (hpool_ge_k : ∀ i ≥ i₀,
      k ≤ (macroStateSeq_broken nba ms0 w htrans i).poolSize)
    (hfrozen : ∀ i ≥ i₀, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq_broken nba ms0 w htrans i).comp (w i))).slice)) :
    ∀ i ≥ i₀, k ≤ kcutLast k (profileAt_broken nba w haccept ms0 hinit htrans i) := by
  -- C1: accepting run visits left children infinitely often.
  have h_c1 := accepting_run_visits_leftChild_inf nba w haccept ms0 hinit htrans
  -- Profile after normalize_broken is a singleton [position], so kcutLast = position.
  -- Stability (profileEqk on singletons) means position is constant for i ≥ i₀.
  -- Monotonicity (profileLEk on singletons) means position is non-increasing.
  intro i hi_ge
  by_contra hcontra
  -- Assume position(ρ_i) = p < k.
  have h_lt : kcutLast k (profileAt_broken nba w haccept ms0 hinit htrans i) < k := by omega
  -- By stability, position is constant p for all j ≥ i.
  have h_const : ∀ j ≥ i,
      kcutLast k (profileAt_broken nba w haccept ms0 hinit htrans j) =
      kcutLast k (profileAt_broken nba w haccept ms0 hinit htrans i) := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj'_le ih =>
      have hj'_i₀ : i₀ ≤ j' := Nat.le_trans hi_ge hj'_le
      have hstab := hstable j' hj'_i₀
      rw [profileEqk] at hstab
      show (kcut k (profileAt_broken nba w haccept ms0 hinit htrans (j'+1))).getLast?.getD 0 =
           (kcut k (profileAt_broken nba w haccept ms0 hinit htrans i)).getLast?.getD 0
      rw [← hstab]
      exact ih
  -- By monotonicity, position(ρ_{j+1}) ≤ position(ρ_j) = p for j ≥ i.
  have h_mono_lt : ∀ j ≥ i,
      kcutLast k (profileAt_broken nba w haccept ms0 hinit htrans (j + 1)) ≤
      kcutLast k (profileAt_broken nba w haccept ms0 hinit htrans j) := by
    intro j hj
    have hj_i₀ : i₀ ≤ j := Nat.le_trans hi_ge hj
    have hmono' := hmono j hj_i₀
    -- Use singleton hypothesis: profiles are [p_j] and [p_{j+1}].
    obtain ⟨p_j, hp_j⟩ := hsingleton j (by omega)
    obtain ⟨p_j1, hp_j1⟩ := hsingleton (j + 1) (by omega)
    rw [hp_j, hp_j1] at hmono'
    rw [hp_j, hp_j1]
    -- profileLEk k [p_{j+1}] [p_j] ↔ p_{j+1} ≤ p_j (by profileLEk_singleton)
    rw [profileLEk_singleton] at hmono'
    -- kcutLast k [p] = p (by kcutLast_singleton)
    rw [kcutLast_singleton, kcutLast_singleton]
    exact hmono'
  -- C1 gives infinitely many left-child visits at steps j ≥ i.
  -- At each such visit, ρ_{j+1} ∈ leftChild(c_j, m_j, w_j).
  -- Case 1 (right child non-empty): left child keeps fresh rank → position > p
  --   → contradicts h_mono_lt (position ≤ p). PROVEN below.
  -- Case 2 (right child empty): left child inherits rank p → position = p
  --   → green rank p < k → priority 2p < 2k → contradicts dominance-minimality.
  --   This requires priority reasoning (priority_even_iff_green + domRank minimality).
  -- The case 1 contradiction alone doesn't close the proof because case 2 is
  -- consistent with monotonicity. The full proof needs both cases.
  -- However, we can derive: if ALL left-child visits have non-empty right
  -- children (case 1), we get an immediate contradiction. The remaining sorry
  -- covers the case where some left-child visits have empty right children.
  have h_visits_inf : ∃ᶠ j in Filter.atTop, j ≥ i ∧
      ∃ m : Fin (macroStateSeq_broken nba ms0 w htrans j).comp.arity,
        (acceptingRun nba w haccept) (j + 1) ∈
          leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j) := by
    have := h_c1
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j, hj_ge, hj_visit⟩ := (Filter.frequently_atTop.mp this) (max N i)
    exact ⟨j, by omega, (by omega : i ≤ j), hj_visit⟩
  -- Get a specific left-child visit j ≥ i.
  obtain ⟨j, hj_ge_i, hj_ge_N, hj_visit⟩ :=
    (Filter.frequently_atTop.mp h_visits_inf) i
  -- hj_visit : ∃ m, ρ_{j+1} ∈ leftChild(c_j, m, w_j)
  obtain ⟨m, hm⟩ := hj_visit
  -- The left child set is non-empty (witness: ρ_{j+1}).
  -- By B1, an entry with .s = leftChild survives into the pruned slice.
  let step_j := step nba (macroStateSeq_broken nba ms0 w htrans j).comp (w j)
  let prune_j := prune step_j
  have h_leftChild_nonempty : (leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j)).Nonempty :=
    ⟨(acceptingRun nba w haccept) (j + 1), hm⟩
  -- B3: the left child entry is in step_j with rank poolSize + m
  have h_step_mem : ⟨leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j),
                     (macroStateSeq_broken nba ms0 w htrans j).poolSize + (m : ℕ)⟩ ∈ step_j :=
    leftChild_rank_is_fresh nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j)
  -- B1: non-empty entry survives prune with same .s
  have h_survives : ∃ e' ∈ prune_j.slice,
      e'.s = leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j) :=
    nonempty_entry_survives_prune step_j
      ⟨leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j),
       (macroStateSeq_broken nba ms0 w htrans j).poolSize + (m : ℕ)⟩
      h_step_mem h_leftChild_nonempty
  obtain ⟨e_surv, h_surv_mem, h_surv_s⟩ := h_survives
  -- e_surv is in the pruned slice with .s = leftChild.
  -- Its rank r = e_surv.r is in the pruned slice's ranks.
  have h_r_in_slice : e_surv.r ∈ prune_j.slice.map (·.r) := by
    simp only [List.mem_map, exists_prop]
    exact ⟨e_surv, h_surv_mem, rfl⟩
  -- By consolidated_rank_tracking: r ∈ ranksAtEmpty ∨ ∃ non-empty entry with rank r
  have h_tracking := consolidated_rank_tracking step_j e_surv.r h_r_in_slice
  -- Position-tracking setup: find e_surv's index in the sorted (pre-normalize_broken) slice.
  let sorted := prune_j.slice.mergeSort (fun (a b : PreEntry Q) => a.r ≤ b.r)
  have hperm := List.mergeSort_perm prune_j.slice (fun (a b : PreEntry Q) => a.r ≤ b.r)
  have h_in_sorted : e_surv ∈ sorted := hperm.mem_iff.mpr h_surv_mem
  obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp h_in_sorted
  have h_rho_in_es : (acceptingRun nba w haccept) (j + 1) ∈ e_surv.s := by
    rw [h_surv_s]; exact hm
  -- [P2-e] Position-tracking: kcutLast k (profileAt_broken (j+1)) = idx
  -- Chain: sorted[idx]=e_surv → normalize_broken[idx].s=e_surv.s → c_{j+1}.sets idx=e_surv.s
  --       → ρ_{j+1}∈sets idx → idxOf=some idx → rankProfile=[idx] → kcutLast=idx
  have h_pos : kcutLast k (profileAt_broken nba w haccept ms0 hinit htrans (j + 1)) = idx := by
    -- Length: (normalize_broken prune_j.slice).length = sorted.length
    have h_norm_eq_sorted : (normalize_broken prune_j.slice).length = sorted.length := by
      show ((prune_j.slice.mergeSort (fun (a b : PreEntry Q) => a.r ≤ b.r)).mapIdx
        (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, i⟩ : PreEntry Q))).length =
        (prune_j.slice.mergeSort (fun (a b : PreEntry Q) => a.r ≤ b.r)).length
      simp only [List.length_mapIdx]
    have hidx_norm : idx < (normalize_broken prune_j.slice).length :=
      h_norm_eq_sorted.symm ▸ hidx_len
    -- (normalize_broken prune_j.slice).get ⟨idx, h⟩ |>.s = e_surv.s
    have h_norm_get_s : ((normalize_broken prune_j.slice).get ⟨idx, hidx_norm⟩).s = e_surv.s := by
      unfold normalize_broken
      show ((List.mapIdx (fun i e => (⟨e.s, i⟩ : PreEntry Q))
        (List.mergeSort prune_j.slice fun a b => decide (a.r ≤ b.r)))[idx]'hidx_norm).s = e_surv.s
      rw [List.getElem_mapIdx, hidx_eq]
    -- c_{j+1}.comp.sets ⟨idx, h⟩ = e_surv.s
    -- Unfold macroStateSeq_broken(j+1) → macroTransition_broken → msComponentTransition_broken → preSliceToComponent_broken
    -- Use show (defeq unification) to avoid rw Fin type issues.
    have h_sets : (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.sets
        ⟨idx, hidx_norm⟩ = e_surv.s := by
      have h1 : (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.sets
          ⟨idx, hidx_norm⟩ = ((normalize_broken prune_j.slice).get ⟨idx, hidx_norm⟩).s := by
        rfl
      rw [h1]; exact h_norm_get_s
    -- ρ_{j+1} ∈ c_{j+1}.comp.sets ⟨idx, h⟩
    have h_rho_in_sets : (acceptingRun nba w haccept) (j + 1) ∈
        (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.sets ⟨idx, hidx_norm⟩ := by
      rw [h_sets]; exact h_rho_in_es
    -- idxOf c_{j+1}.comp ρ_{j+1} = some ⟨idx, h⟩
    have h_rc := run_containment_broken nba w haccept ms0 hinit htrans (j + 1)
    let ρ := acceptingRun nba w haccept
    have h_idxOf : (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.idxOf
        (ρ (j + 1)) = some ⟨idx, hidx_norm⟩ := by
      have h_ex : ∃ i : Fin (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity,
          ρ (j + 1) ∈ (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.sets i :=
        ⟨⟨idx, hidx_norm⟩, h_rho_in_sets⟩
      have h_choose_spec := Classical.choose_spec h_ex
      have h_choose_eq : Classical.choose h_ex = ⟨idx, hidx_norm⟩ := by
        apply (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.idxOf_unique
        · exact h_choose_spec
        · exact h_rho_in_sets
      rw [Component.idxOf, dif_pos h_ex, h_choose_eq]
    -- profileAt_broken (j+1) = [idx]
    have h_profile : profileAt_broken nba w haccept ms0 hinit htrans (j + 1) = [idx] := by
      show rankProfileOf (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp
          (ρ (j + 1)) h_rc = [idx]
      rw [rankProfileOf, h_idxOf]
      show rankProfile (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp ⟨idx, hidx_norm⟩ = [idx]
      -- parent i = none (from rank = id, which is rfl)
      have hpar : (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.parent ⟨idx, hidx_norm⟩ = none := by
        show (if h : ∃ k, _ then _ else _) = none
        split
        · next h =>
          obtain ⟨k, hk_gt, hk_rank_lt, _⟩ := h
          have hrank_k : ((macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.rank k : ℕ) = (k : ℕ) := by rfl
          have hrank_i : ((macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.rank ⟨idx, hidx_norm⟩ : ℕ) = idx := by rfl
          have hk_rank_lt_nat := Fin.lt_def.mp hk_rank_lt
          rw [hrank_k, hrank_i] at hk_rank_lt_nat
          exact absurd (Nat.lt_trans hk_rank_lt_nat hk_gt) (Nat.lt_irrefl _)
        · rfl
      -- rankProfile c i = (walkUp c c.arity i).reverse; unfold and use hpar
      have hpos : 0 < (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity :=
        (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity_pos
      have hrank : ∀ i : Fin (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity,
          ((macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.rank i : ℕ) = (i : ℕ) := fun _ => rfl
      have hpos : 0 < (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity :=
        (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity_pos
      have h_arity_eq : (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity =
          (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity - 1 + 1 := by omega
      simp only [rankProfile]
      have h_walkUp : walkUp (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp
          (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity ⟨idx, hidx_norm⟩ =
          walkUp (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp
          ((macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity - 1 + 1) ⟨idx, hidx_norm⟩ := by
        exact @Eq.subst ℕ (fun x =>
          walkUp (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp x ⟨idx, hidx_norm⟩ =
          walkUp (macroStateSeq_broken nba ms0 w htrans (j + 1)).comp
            ((macroStateSeq_broken nba ms0 w htrans (j + 1)).comp.arity - 1 + 1) ⟨idx, hidx_norm⟩)
          _ _ h_arity_eq.symm rfl
      rw [h_walkUp, walkUp_succ, hpar, List.reverse_singleton, hrank]
    rw [h_profile, kcutLast_singleton]
  rcases h_tracking with h_in_empty | h_from_nonempty
  · -- Case A: r ∈ ranksAtEmpty → r is GREEN
    have h_green : e_surv.r ∈ prune_j.green :=
      (green_iff_in_slice_and_ranksAtEmpty step_j e_surv.r).mpr ⟨h_r_in_slice, h_in_empty⟩
    have hj_i₀ : i₀ ≤ j := Nat.le_trans hi_ge hj_ge_i
    have hk := hdomrank_ge_k j hj_i₀
    -- domRank ≥ k. If r < k and r ∈ G, then r ∈ G ++ R,
    -- so domRank = minD 1 (G ++ R) ≤ r < k, contradicting domRank ≥ k.
    by_cases hrk : e_surv.r < k
    · -- r < k and green → domRank ≤ r < k, contradicting domRank ≥ k
      have hdom := domRank_le_of_green step_j e_surv.r h_green
      have hk' : k ≤ (prune step_j).domRank := hk
      omega
    · -- r ≥ k: counting → idx ≥ k; position-tracking → kcutLast = idx; h_const → idx < k. Contradiction.
      have hj_i₀ : i₀ ≤ j := Nat.le_trans hi_ge hj_ge_i
      have hfrozen_j := hfrozen j hj_i₀
      have h_sorted := normalize_broken_sorts_by_rank prune_j.slice
      have hidx_r : (sorted[idx]'hidx_len).r = e_surv.r := by rw [hidx_eq]
      have h_count_eq : (sorted.filter (fun e => e.r < k)).length =
          (prune_j.slice.filter (fun e => e.r < k)).length :=
        List.Perm.length_eq (hperm.filter (fun e => e.r < k))
      have h_count_le_idx : (sorted.filter (fun e => e.r < k)).length ≤ idx :=
        sorted_rank_count_below _ k h_sorted idx hidx_len (by rw [hidx_r]; omega)
      have hidx_ge_k : k ≤ idx :=
        Nat.le_trans (by rw [h_count_eq]; exact hfrozen_j) h_count_le_idx
      have h_const_j1 := h_const (j + 1) (by omega)
      rw [h_pos] at h_const_j1
      omega
  · -- Case B: ∃ non-empty entry with rank r
    have hj_i₀ : i₀ ≤ j := Nat.le_trans hi_ge hj_ge_i
    have hk := hdomrank_ge_k j hj_i₀
    by_cases hrk : e_surv.r < k
    · -- r < k from a non-empty entry. With hpool_ge_k: poolSize ≥ k > r.
      -- The left child's fresh rank is poolSize + m ≥ poolSize ≥ k > r.
      -- So r < poolSize + m (the left child's original rank).
      -- By consolidated_lt_original_in_ranksAtEmpty: r ∈ ranksAtEmpty.
      -- By green_iff_in_slice_and_ranksAtEmpty: r is GREEN.
      -- By hk_domrank: domRank = k > r, so green r < k → domRank ≤ r < k, contradiction.
      have hpool := hpool_ge_k j hj_i₀
      have h_lt_orig : e_surv.r ≠ (macroStateSeq_broken nba ms0 w htrans j).poolSize + (m : ℕ) := by
        omega
      have h_surv_spec : ∃ e' ∈ prune_j.slice,
          e'.s = leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j) ∧
          e'.r = e_surv.r :=
        ⟨e_surv, h_surv_mem, h_surv_s, rfl⟩
      have hunique : ∀ e' ∈ step_j,
          e'.s = leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j) →
          e'.r = (macroStateSeq_broken nba ms0 w htrans j).poolSize + (m : ℕ) := by
        intro e' he' hs'
        have h_mem : e' ∈ step nba (macroStateSeq_broken nba ms0 w htrans j).comp (w j) := he'
        simp only [step, List.mem_flatMap] at h_mem
        obtain ⟨n, hn_mem, hn_in⟩ := h_mem
        have hn_val : n < (macroStateSeq_broken nba ms0 w htrans j).comp.arity := List.mem_range.mp hn_mem
        rw [dif_pos hn_val] at hn_in
        simp only [List.mem_cons, List.mem_singleton] at hn_in
        rcases hn_in with heq1 | heq2
        · let n_fin : Fin (macroStateSeq_broken nba ms0 w htrans j).comp.arity := ⟨n, hn_val⟩
          have hs_eq : leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp n_fin (w j) =
              leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j) := by
            have : e'.s = _ := hs'; rw [heq1] at this; exact this
          by_cases hnm : (n : ℕ) = (m : ℕ)
          · have : e'.r = (macroStateSeq_broken nba ms0 w htrans j).poolSize + n := by rw [heq1]
            omega
          · exfalso
            have hne : n_fin ≠ m := by
              intro h; apply hnm; have : n_fin.val = m.val := Fin.val_inj.mpr h; exact this
            have h_disj : Disjoint
                (leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp n_fin (w j))
                (leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j)) := by
              have hrs : Disjoint
                  (reducedSucc nba (macroStateSeq_broken nba ms0 w htrans j).comp n_fin (w j))
                  (reducedSucc nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j)) :=
                reducedSucc_disjoint nba (macroStateSeq_broken nba ms0 w htrans j).comp n_fin m (w j) hne
              exact Set.disjoint_of_subset
                (@Set.inter_subset_left _ (reducedSucc nba (macroStateSeq_broken nba ms0 w htrans j).comp n_fin (w j)) nba.accept)
                (@Set.inter_subset_left _ (reducedSucc nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j)) nba.accept)
                hrs
            have h_nonempty : (leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j)).Nonempty :=
              h_leftChild_nonempty
            rw [← hs_eq] at h_nonempty
            exact absurd h_nonempty (by
              have h_inter : (leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp n_fin (w j)) ∩
                     (leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j)) = ∅ :=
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
        ⟨leftChild nba (macroStateSeq_broken nba ms0 w htrans j).comp m (w j),
         (macroStateSeq_broken nba ms0 w htrans j).poolSize + (m : ℕ)⟩
        h_step_mem h_leftChild_nonempty hunique e_surv.r h_surv_spec h_lt_orig
      have h_green : e_surv.r ∈ prune_j.green :=
        (green_iff_in_slice_and_ranksAtEmpty step_j e_surv.r).mpr ⟨h_r_in_slice, h_in_empty⟩
      have hdom := domRank_le_of_green step_j e_surv.r h_green
      have hk' : k ≤ (prune step_j).domRank := hk
      omega
    · -- r ≥ k: same counting + position-tracking as Case A
      have hj_i₀ : i₀ ≤ j := Nat.le_trans hi_ge hj_ge_i
      have hfrozen_j := hfrozen j hj_i₀
      have h_sorted := normalize_broken_sorts_by_rank prune_j.slice
      have hidx_r : (sorted[idx]'hidx_len).r = e_surv.r := by rw [hidx_eq]
      have h_count_eq : (sorted.filter (fun e => e.r < k)).length =
          (prune_j.slice.filter (fun e => e.r < k)).length :=
        List.Perm.length_eq (hperm.filter (fun e => e.r < k))
      have h_count_le_idx : (sorted.filter (fun e => e.r < k)).length ≤ idx :=
        sorted_rank_count_below _ k h_sorted idx hidx_len (by rw [hidx_r]; omega)
      have hidx_ge_k : k ≤ idx :=
        Nat.le_trans (by rw [h_count_eq]; exact hfrozen_j) h_count_le_idx
      have h_const_j1 := h_const (j + 1) (by omega)
      rw [h_pos] at h_const_j1
      omega

/-- **Soundness (det:1454–1536): if the NBA accepts `w`, the DPA accepts `w`.**

    This theorem assembles the four proof steps:
    1. Profile monotonicity (`hmono`): profiles get lex-smaller at each step.
    2. Profile stabilization (`profileAt_stabilizes`): k-cuts stabilize after `i₀`.
    3. Last rank ≥ k (`step3_4_combined`): after stabilization, the last rank
       in the k-cut is ≥ k (the rank is "active").
    4. Conclusion (`soundness_conclusion`): rank `k` is active i.o. and never
       red → priority `2k` is the smallest i.o. priority → DPA accepts.

    `hmono` is taken as a hypothesis (R8b is deferred — it requires
    cross-component profile comparison). `hbounded` is discharged automatically
    by `profileAt_hbounded` (pool size bounded by `|Q|`). The remaining
    steps are fully proven except the priority bridge. -/
theorem soundness (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ)
    (hmono : ∀ i, profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (profileAt nba w haccept ms0 hinit htrans i))
    (hdomrank_ge_k : ∀ i ≥ 1,
      k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank)
    (hpool_ge_k : ∀ i ≥ 1,
      k ≤ (macroStateSeq nba ms0 w htrans i).poolSize)
    (hfrozen : ∀ i ≥ 1, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice)) :
    -- The smallest infinitely-often priority is even.
    ∃ m, (∀ j, ∃ i ≥ j,
      (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).priority = m) ∧
      Even m ∧
      ∀ m' < m, ∃ i₀, ∀ i ≥ i₀,
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).priority ≠ m' := by
  -- Discharge hbounded automatically via profileAt_hbounded.
  obtain ⟨bound, hbounded⟩ := profileAt_hbounded nba w haccept ms0 hinit htrans k
  -- Step 2: Profile stabilization → ∃ i₀, profiles k-cut stable for i ≥ i₀.
  obtain ⟨i₀_raw, hstable_raw⟩ :=
    profileAt_stabilizes nba w haccept ms0 hinit htrans k bound hmono hbounded
  -- Use i₀ = max(i₀_raw, 1) to ensure hi₀_pos : 1 ≤ i₀.
  -- Stability still holds since i ≥ max(i₀_raw, 1) → i ≥ i₀_raw.
  set i₀ := max i₀_raw 1
  have hi₀_pos : 1 ≤ i₀ := Nat.le_max_right i₀_raw 1
  have hstable : ∀ i ≥ i₀,
    profileEqk k (profileAt nba w haccept ms0 hinit htrans i)
                (profileAt nba w haccept ms0 hinit htrans (i + 1)) := by
    intro i hi
    exact hstable_raw i (by omega : i₀_raw ≤ i)
  -- Step 3+4: After stabilization, kcutLast k (profileAt i) ≥ k for i ≥ i₀.
  have h_step3_4 := step3_4_combined nba w haccept ms0 hinit htrans k i₀
    hstable (fun i hi => hmono i) hi₀_pos
    (fun i hi => hdomrank_ge_k i (by omega : 1 ≤ i))
    (fun i hi => hpool_ge_k i (by omega : 1 ≤ i))
    (fun i hi => hfrozen i (by omega : 1 ≤ i))
  -- Step 4 (green i.o.): rank k is active i.o. → priority 2k i.o.
  -- From h_step3_4: kcutLast ≥ k → k is active.
  -- From C1 + accepting run: k is visited i.o. → priority 2k appears i.o.
  -- This bridge requires connecting kcutLast ≥ k to the priority sequence.
  sorry

end LeanNbadet.Determinize.Soundness
