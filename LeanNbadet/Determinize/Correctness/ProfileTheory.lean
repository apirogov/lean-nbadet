import Cslib.Computability.Automata.NA.Basic
import Mathlib.Data.List.TakeWhile

/-!
# Profile theory: k-cuts and the lex ordering on rank profiles (det:1348–1506)

Pure list-theoretic foundations of the soundness argument. This module has no
dependency on the rank tree (`Component`, `walkUp`, `rankProfile`) nor on the
transition pipeline — it operates on `List ℕ` alone.

## Contents
- The **k-cut** `kcut` / `kcutLast` and their basic laws (det:1397–1398).
- The **profile orderings** `profileLT`, `profileLEk`, `profileEqk`:
  (ir)reflexivity, asymmetry, transitivity, append/cons behaviour, and their
  interplay (`profileLEk_of_profileLT`, `profileLEk_of_pointwise_le`).
- The **`profileRank` encoding** (base-(M+2) lexicographic embedding) and
  `profileLT_rank`: `profileLT a b → profileRank a < profileRank b`.
- Bounded non-increasing sequence stabilization (`aux_anti_bounded_stabilizes`,
  `frequently_le_min_eventually_ge`) and **`profile_stabilizes`** (det:1498–1506):
  a `⪯_k`-monotone sequence of profiles with bounded k-cuts eventually stabilizes.
-/

namespace LeanNbadet.Determinize.Soundness

attribute [local instance] Classical.propDecidable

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

/-- **The k-cut is prefix-monotone in the cut level** (thesis step 2's
    det:1489-1491 deduction): for `k <= k'`, `kcut k p` is a prefix of
    `kcut k' p`.  Unconditional: the `takeWhile` block only grows with the
    level, and the inclusive boundary (the first rank `>= k`) either falls
    inside the larger block or coincides with the `k'`-boundary. -/
lemma kcut_prefix_of_le (k k' : ℕ) (p : List ℕ) (h : k ≤ k') :
    kcut k p <+: kcut k' p := by
  induction p with
  | nil => simp [kcut]
  | cons a p ih =>
    rcases Nat.lt_or_ge a k with hak | hak
    · have hak' : a < k' := Nat.lt_of_lt_of_le hak h
      have h1 : kcut k (a :: p) = a :: kcut k p := by
        simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
          decide_eq_true_iff.mpr hak]
        cases hd : p.dropWhile (· < k) with
        | nil => simp []
        | cons b t => simp []
      have h2 : kcut k' (a :: p) = a :: kcut k' p := by
        simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
          decide_eq_true_iff.mpr hak']
        cases hd : p.dropWhile (· < k') with
        | nil => simp []
        | cons b t => simp []
      rw [h1, h2]
      obtain ⟨t, ht⟩ := ih
      exact ⟨t, by simp [ht, List.cons_append]⟩
    · have hka : k ≤ a := hak
      rcases Nat.lt_or_ge a k' with hak' | hak'
      · -- k ≤ a < k': the k-cut stops at a (just [a]), the k'-cut continues
        have h1 : kcut k (a :: p) = [a] := by
          simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
            decide_eq_false_iff_not.mpr (Nat.not_lt.mpr hka)]
          simp
        have h2 : kcut k' (a :: p) = a :: kcut k' p := by
          simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
            decide_eq_true_iff.mpr hak']
          cases hd : p.dropWhile (· < k') with
          | nil => simp []
          | cons b t => simp []
        rw [h1, h2]
        exact ⟨kcut k' p, rfl⟩
      · -- k' ≤ a: both cuts stop at a
        have h1 : kcut k (a :: p) = [a] := by
          simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
            decide_eq_false_iff_not.mpr (Nat.not_lt.mpr hka)]
          simp
        have h2 : kcut k' (a :: p) = [a] := by
          simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
            decide_eq_false_iff_not.mpr (Nat.not_lt.mpr hak')]
          simp
        rw [h1, h2]

/-- The k-cut is a sublist of the profile. -/
lemma kcut_subset_self (k : ℕ) (p : List ℕ) : ∀ x ∈ kcut k p, x ∈ p := by
  intro x hx
  unfold kcut at hx
  have hsplit : p.takeWhile (· < k) ++ p.dropWhile (· < k) = p := by simp
  rcases List.mem_append.mp hx with hm | hm
  · rw [← hsplit]
    exact List.mem_append.mpr (Or.inl hm)
  · have hmem : x ∈ p.dropWhile (· < k) := by
      cases hd : p.dropWhile (· < k) with
      | nil => rw [hd] at hm; simp at hm
      | cons h t =>
        rw [hd] at hm
        simp only [List.mem_singleton] at hm
        obtain ⟨rfl⟩ := hm
        exact List.mem_cons_self
    rw [← hsplit]
    exact List.mem_append.mpr (Or.inr hmem)

/-- The k-cut's boundary rank is bounded by any bound for the whole profile. -/
lemma kcutLast_le_of_forall_le {k : ℕ} {p : List ℕ} (r : ℕ)
    (hr : ∀ x ∈ p, x ≤ r) : kcutLast k p ≤ r := by
  unfold kcutLast
  cases hgl : (kcut k p).getLast? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    exact hr x (kcut_subset_self k p x (List.mem_of_getLast? hgl))

/-- The k-cut's boundary rank, when it equals `k`, is an element of the
    profile (k-never-red engine: the boundary node of the chain has rank `k`). -/
lemma kcutLast_eq_mem {k : ℕ} {p : List ℕ} (hk : k ≠ 0)
    (h : kcutLast k p = k) : k ∈ p := by
  by_cases hdrop : p.dropWhile (· < k) = []
  · -- no element ≥ k: the k-cut is the whole profile, so k is its last
    have hsplit : p.takeWhile (· < k) ++ p.dropWhile (· < k) = p := by simp
    rw [hdrop] at hsplit
    have hkcut : kcut k p = p := by
      simp only [kcut]
      simp [hdrop, hsplit]
    have hlast : kcutLast k p = p.getLast?.getD 0 := by
      unfold kcutLast; rw [hkcut]
    rw [hlast] at h
    cases hgl : p.getLast? with
    | none => rw [hgl] at h; simp at h; exact absurd h.symm hk
    | some x =>
      rw [hgl] at h
      simp only [Option.getD_some] at h
      have hxmem : x ∈ p := List.mem_of_getLast? hgl
      rw [← h]
      exact hxmem
  · -- the boundary hd = the dropWhile's head; kcut = takeWhile ++ [hd]
    obtain ⟨hd, tl, hdrop_eq⟩ := List.exists_cons_of_ne_nil hdrop
    have hkcut : kcut k p = p.takeWhile (· < k) ++ [hd] := by
      simp only [kcut]
      simp [hdrop_eq]
    have hlast : kcutLast k p = hd := by
      unfold kcutLast; rw [hkcut, List.getLast?_concat]
      rfl
    rw [hlast] at h
    have hhd : hd ∈ p := by
      have hsplit : p.takeWhile (· < k) ++ p.dropWhile (· < k) = p := by simp
      rw [← hsplit, hdrop_eq]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    rw [← h]
    exact hhd

/-- Dropping a prefix of a list of length `l₁` from `l₁ ++ l₂` yields `l₂`. -/
theorem List.drop_append_eq {α : Type*} :
    ∀ (l₁ l₂ : List α), (l₁ ++ l₂).drop l₁.length = l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; simp
  | cons a t ih =>
    intro l₂
    show (t ++ l₂).drop t.length = l₂
    exact ih l₂

/-- Dropping a prefix preserves `Pairwise`. -/
theorem List.drop_pairwise {α : Type*} {R : α → α → Prop} :
    ∀ (n : ℕ) (l : List α), l.Pairwise R → (l.drop n).Pairwise R := by
  intro n
  induction n with
  | zero => intro l h; simpa using h
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact List.Pairwise.nil
    | cons a t =>
      show (t.drop n).Pairwise R
      cases h with
      | cons _ htail => exact ih t htail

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
  simp only [List.length_singleton, Nat.min_self]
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

/-- The k-cut of a cons-list: the head either extends the `takeWhile` block
    (when `< k`) or IS the inclusive boundary (when `≥ k`). -/
lemma kcut_cons (k : ℕ) (x : ℕ) (p : List ℕ) :
    kcut k (x :: p) = if x < k then x :: kcut k p else [x] := by
  unfold kcut
  simp only [List.takeWhile_cons, List.dropWhile_cons, decide_eq_true_eq]
  by_cases hx : x < k
  · rw [if_pos hx, if_pos hx, if_pos hx, List.cons_append]
  · rw [if_neg hx, if_neg hx, if_neg hx]
    simp

/-- The head of the k-cut equals the head of the list (for nonempty lists):
    the first element survives either into `takeWhile` or into the boundary. -/
lemma kcut_head {k : ℕ} {A : List ℕ} (hA : A ≠ []) :
    (kcut k A).head? = A.head? := by
  cases A with
  | nil => exact absurd rfl hA
  | cons a rest =>
    show (kcut k (a :: rest)).head? = some a
    unfold kcut
    by_cases hk : decide (a < k) = true
    · simp only [List.takeWhile_cons,  List.dropWhile_cons, hk]
      cases hdw : rest.dropWhile (· < k) with
      | nil => simp
      | cons b t => simp
    · have hnot : ¬ decide (a < k) := by omega
      have hd : decide (a < k) = false := by simp [hnot]
      simp only [List.takeWhile_cons,  List.dropWhile_cons, hd]
      simp

/-- The k-cut of a nonempty list is nonempty. -/
lemma kcut_ne_nil_of_ne_nil {k : ℕ} {A : List ℕ} (hA : A ≠ []) : kcut k A ≠ [] := by
  cases hkc : kcut k A with
  | nil =>
    exfalso
    have h_head := kcut_head (k := k) (A := A) hA
    rw [hkc] at h_head
    cases A with
    | nil => exact hA rfl
    | cons a t => simp at h_head
  | cons a t => exact List.cons_ne_nil a t

/-! ## kcut monotonicity (WP-2 endgame asset, Sep 5)

`profileLT a b` descends to the k-cuts: either the cuts stay strictly
`profileLT`-ordered, or they coincide (when the divergence/boundary happens
at or after the ≥k boundary).  Engine of the equality-refinement route: with
`hmono` + `hstable` it forces the tracked chain and the reducedSucc chain to
share their k-cut boundary node. -/

/-- **kcut passes through small heads:** if `x < k`, the k-cut of `x :: l` is
    `x ::` the k-cut of `l`. -/
lemma kcut_cons_lt_of_lt (k x : ℕ) (l : List ℕ) (hx : x < k) :
    kcut k (x :: l) = x :: kcut k l := by
  simp only [kcut, List.takeWhile_cons, List.dropWhile_cons]
  have hxk : decide (x < k) = true := decide_eq_true hx
  simp only [hxk, if_true, List.cons_append]

/-- **kcut stops at large heads:** if `k ≤ x`, the k-cut of `x :: l` is `[x]`. -/
lemma kcut_cons_ge_of_le (k x : ℕ) (l : List ℕ) (hx : k ≤ x) :
    kcut k (x :: l) = [x] := by
  simp only [kcut, List.takeWhile_cons, List.dropWhile_cons]
  have hxk : decide (x < k) = false := decide_eq_false (Nat.not_lt.mpr hx)
  simp only [hxk]
  cases h : l.dropWhile (fun z => decide (z < k)) with
  | nil => rfl
  | cons h' t => rfl

/-- **Boundary-exclusion (the engine of k-never-red):** in a strictly
    increasing list whose k-cut ends at the boundary rank `m ≥ k` (with `m` on
    the list), every element strictly below `m` is strictly below `k` — the
    boundary is the FIRST element ≥ k, so nothing in `[k, m)` lies on the list. -/
lemma kcutLast_members_below {k m x : ℕ} {l : List ℕ}
    (hinc : l.Pairwise (· < ·)) (hml : kcutLast k l = m) (hmem : m ∈ l)
    (hge : k ≤ m) (hxl : x ∈ l) (hxlt : x < m) : x < k := by
  induction l with
  | nil => cases hxl
  | cons a l' ih =>
    cases hinc with
    | cons hall ht =>
      rcases List.mem_cons.mp hxl with hx_eq | hxmem
      · -- x = a
        by_cases hak : a < k
        · rw [hx_eq]; exact hak
        · -- a ≥ k: the cut is the singleton [a], so m = a; but x = a < m = a
          unfold kcutLast at hml
          rw [kcut_cons_ge_of_le k a l' (by omega : k ≤ a)] at hml
          rw [List.getLast?_singleton, Option.getD_some] at hml
          rw [hx_eq] at hxlt
          omega
      · -- x ∈ l'
        by_cases hak : a < k
        · -- the cut gains the head: kcutLast is preserved (l' ≠ [] since m ≥ k > a ∈ l')
          have hl'ne : l' ≠ [] := by
            intro hnil
            subst hnil
            rw [List.mem_singleton] at hmem
            subst hmem
            unfold kcutLast at hml
            rw [kcut_singleton k m, List.getLast?_singleton, Option.getD_some] at hml
            omega
          have hlast : kcutLast k (a :: l') = kcutLast k l' := by
            unfold kcutLast
            rw [kcut_cons_lt_of_lt k a l' hak]
            cases hkc : kcut k l' with
            | nil => exact absurd hkc (kcut_ne_nil_of_ne_nil hl'ne)
            | cons c t => simp
          have hmem' : m ∈ l' := by
            rcases List.mem_cons.mp hmem with hm_eq | hmem'
            · subst hm_eq
              omega
            · exact hmem'
          exact ih ht (hlast.symm.trans hml) hmem' hxmem
        · -- a ≥ k: the cut is the singleton [a], so m = a; then x ∈ l' gives a < x < a
          unfold kcutLast at hml
          rw [kcut_cons_ge_of_le k a l' (by omega : k ≤ a)] at hml
          rw [List.getLast?_singleton, Option.getD_some] at hml
          subst hml
          have := hall x hxmem
          omega

private lemma list_lt_cons_cons {X' Y' : List ℕ} (d : ℕ) :
    d :: X' < d :: Y' ↔ X' < Y' := by
  constructor
  · intro h
    cases h with
    | rel hxy => exact absurd hxy (Nat.lt_irrefl d)
    | cons h' => exact h'
  · exact fun h => List.Lex.cons h

/-- **Cons-lift for `profileLT`:** prepending the same head preserves the
    order. -/
lemma profileLT_cons_cons {X Y : List ℕ} (d : ℕ) (h : profileLT X Y) :
    profileLT (d :: X) (d :: Y) := by
  unfold profileLT at h ⊢
  rw [List.length_cons, List.length_cons, Nat.add_min_add_right]
  have htake : ∀ Z : List ℕ,
      (d :: Z).take (min X.length Y.length + 1) = d :: Z.take (min X.length Y.length) := by
    intro Z
    rw [List.take_cons (by omega), Nat.add_sub_cancel]
  rcases h with hlex | ⟨heq, hgt⟩
  · refine Or.inl ?_
    rw [htake X, htake Y]
    exact (list_lt_cons_cons d).mpr hlex
  · have heq' : (d :: X).take (min X.length Y.length + 1)
        = (d :: Y).take (min X.length Y.length + 1) := by
      rw [htake X, htake Y, heq]
    have hlen' : (d :: X).length > (d :: Y).length := by
      show X.length + 1 > Y.length + 1
      omega
    exact Or.inr ⟨heq', hlen'⟩

/-- **Head divergence dominates `profileLT`:** if the heads satisfy `x < y`,
    the cons-lists are profileLT-ordered regardless of the tails. -/
lemma profileLT_of_head_lt {x y : ℕ} (h : x < y) (X Y : List ℕ) :
    profileLT (x :: X) (y :: Y) := by
  unfold profileLT
  rw [List.length_cons, List.length_cons, Nat.add_min_add_right]
  refine Or.inl ?_
  rw [List.take_cons (by omega), List.take_cons (by omega)]
  exact List.Lex.rel h

private lemma List.drop_eq_getElem_cons {l : List ℕ} {t : ℕ} (h : t < l.length) :
    l.drop t = l[t] :: l.drop (t + 1) := by
  cases hd : l.drop t with
  | nil =>
    exfalso
    have hlen : (l.drop t).length = l.length - t := by simp [List.length_drop]
    rw [hd, List.length_nil] at hlen
    omega
  | cons x xs =>
    have h0 : l[t]? = some x := by
      have hdrop := List.getElem?_drop (xs := l) (i := t) (j := 0)
      rw [hd] at hdrop
      simpa using hdrop.symm
    have hxeq : x = l[t]'h :=
      Option.some.inj (h0.symm.trans (List.getElem?_eq_getElem h))
    have hxs : xs = l.drop (t + 1) := by
      have hdd : List.drop 1 (l.drop t) = l.drop (t + 1) :=
        List.drop_drop (i := 1) (j := t)
      rw [hd] at hdd
      simpa using hdd
    rw [hxeq, hxs]

/-- **Divergence extraction from list-lex:** `l₁ < l₂` with equal lengths
    diverges at some index: the first `t` elements agree, and the drops have
    heads `x < y`. -/
lemma list_lt_diverge {l₁ l₂ : List ℕ} (h : l₁ < l₂) (hlen : l₁.length = l₂.length) :
    ∃ t x y : ℕ, t < l₁.length ∧ l₁.take t = l₂.take t ∧ x < y ∧
      l₁.drop t = x :: l₁.drop (t + 1) ∧ l₂.drop t = y :: l₂.drop (t + 1) := by
  induction l₁ generalizing l₂ with
  | nil =>
    exfalso
    have hl2 : l₂ = [] := by
      cases l₂ with
      | nil => rfl
      | cons y t => simp only [List.length_cons, List.length_nil] at hlen; omega
    rw [hl2] at h
    cases h
  | cons u l₁' ih =>
    cases l₂ with
    | nil => exact absurd h (by cases h)
    | cons v l₂' =>
      have hlen' : l₁'.length = l₂'.length := by
        simp only [List.length_cons] at hlen
        omega
      cases h with
      | rel hxy =>
        have ht : (0 : ℕ) < (u :: l₁').length := by simp
        have htake0 : (u :: l₁').take 0 = (v :: l₂').take 0 := rfl
        have hd0u : (u :: l₁').drop 0 = u :: (u :: l₁').drop 1 :=
          List.drop_eq_getElem_cons (by simp : (0 : ℕ) < (u :: l₁').length)
        have hd0v : (v :: l₂').drop 0 = v :: (v :: l₂').drop 1 :=
          List.drop_eq_getElem_cons (by simp : (0 : ℕ) < (v :: l₂').length)
        exact ⟨0, u, v, ht, htake0, hxy, hd0u, hd0v⟩
      | cons h' =>
        obtain ⟨t, x, y, ht, hpre, hxy, hd1, hd2⟩ := ih h' hlen'
        refine ⟨t + 1, x, y, by simp only [List.length_cons] at ⊢; omega, ?_, hxy, ?_, ?_⟩
        · rw [List.take_cons (by omega), List.take_cons (by omega),
            Nat.add_sub_cancel, hpre]
        · have h1 : (u :: l₁').drop (t + 1) = l₁'.drop t :=
            List.drop_cons (by omega)
          have h2 : (u :: l₁').drop (t + 1 + 1) = l₁'.drop (t + 1) :=
            List.drop_cons (by omega)
          rw [h1, h2, hd1]
        · have h1 : (u :: l₂').drop (t + 1) = l₂'.drop t :=
            List.drop_cons (by omega)
          have h2 : (u :: l₂').drop (t + 1 + 1) = l₂'.drop (t + 1) :=
            List.drop_cons (by omega)
          rw [h1, h2, hd2]

/-- **Divergence descent:** if `a` and `b` agree on their first `t` elements
    and their `t`-th elements satisfy `x < y`, the k-cuts are strictly
    profileLT-ordered. -/
lemma kcut_mono_of_common_prefix_lt (k : ℕ) :
    ∀ (pre : List ℕ) (x y : ℕ) (s₁ s₂ : List ℕ), x < y →
    kcut k (pre ++ x :: s₁) = kcut k (pre ++ y :: s₂) ∨
    profileLT (kcut k (pre ++ x :: s₁)) (kcut k (pre ++ y :: s₂)) := by
  intro pre
  induction pre with
  | nil =>
    simp only [List.nil_append]
    intro x y s₁ s₂ hxy
    rcases Nat.lt_or_ge x k with hxk | hxk
    · rw [kcut_cons_lt_of_lt k x s₁ hxk]
      rcases Nat.lt_or_ge y k with hyk | hyk
      · rw [kcut_cons_lt_of_lt k y s₂ hyk]
        exact Or.inr (profileLT_of_head_lt hxy (kcut k s₁) (kcut k s₂))
      · rw [kcut_cons_ge_of_le k y s₂ hyk]
        exact Or.inr (profileLT_of_head_lt hxy (kcut k s₁) [])
    · rw [kcut_cons_ge_of_le k x s₁ hxk, kcut_cons_ge_of_le k y s₂ (by omega)]
      exact Or.inr (profileLT_singleton.mpr hxy)
  | cons d pre' ih =>
    simp only [List.cons_append]
    intro x y s₁ s₂ hxy
    rcases Nat.lt_or_ge d k with hdk | hdk
    · rw [kcut_cons_lt_of_lt k d (pre' ++ x :: s₁) hdk,
          kcut_cons_lt_of_lt k d (pre' ++ y :: s₂) hdk]
      rcases ih x y s₁ s₂ hxy with heq | hlt
      · exact Or.inl (by rw [heq])
      · exact Or.inr (profileLT_cons_cons d hlt)
    · rw [kcut_cons_ge_of_le k d (pre' ++ x :: s₁) hdk,
          kcut_cons_ge_of_le k d (pre' ++ y :: s₂) hdk]
      exact Or.inl rfl

/-- **Prefix descent:** if `b` is a proper prefix of `a`, the k-cuts are equal
    (when `b` has a ≥k boundary) or strictly profileLT-ordered. -/
lemma kcut_mono_of_prefix (k : ℕ) :
    ∀ (b a : List ℕ), b <+: a → b ≠ a →
    kcut k b = kcut k a ∨ profileLT (kcut k a) (kcut k b) := by
  intro b
  induction b with
  | nil =>
    intro a _ hne
    have ha : a ≠ [] := fun h => hne (by rw [h])
    have hcut_a : kcut k a ≠ [] := kcut_ne_nil_of_ne_nil ha
    have hlen_pos : 0 < (kcut k a).length := by
      by_contra h0
      exact hcut_a (List.length_eq_zero_iff.mp (by omega))
    refine Or.inr ?_
    unfold profileLT
    have hnil : kcut k [] = [] := rfl
    have hm0 : min (kcut k a).length (kcut k []).length = 0 := by
      rw [hnil, List.length_nil]
      exact Nat.min_eq_right (Nat.zero_le _)
    show List.take (min (kcut k a).length (kcut k []).length) (kcut k a)
        < List.take (min (kcut k a).length (kcut k []).length) (kcut k [])
        ∨ List.take (min (kcut k a).length (kcut k []).length) (kcut k a)
          = List.take (min (kcut k a).length (kcut k []).length) (kcut k [])
          ∧ (kcut k []).length < (kcut k a).length
    rw [hm0, List.take_zero]
    exact Or.inr ⟨rfl, hlen_pos⟩
  | cons d b' ih =>
    intro a hpre hne
    obtain ⟨rest, rfl⟩ := hpre
    simp only [List.cons_append]
    rcases Nat.lt_or_ge d k with hdk | hdk
    · rw [kcut_cons_lt_of_lt k d (b' ++ rest) hdk, kcut_cons_lt_of_lt k d b' hdk]
      have hrest : rest ≠ [] := by
        intro h0
        exact hne (by rw [h0]; simp)
      have hbne : b' ≠ b' ++ rest := by
        intro h0
        have hl : rest.length = 0 := by
          have h1 := congrArg List.length h0
          simp only [List.length_append] at h1
          omega
        exact hrest (List.length_eq_zero_iff.mp hl)
      rcases ih (b' ++ rest) ⟨rest, rfl⟩ hbne with heq | hlt
      · exact Or.inl (by rw [heq])
      · exact Or.inr (profileLT_cons_cons d hlt)
    · rw [kcut_cons_ge_of_le k d (b' ++ rest) hdk, kcut_cons_ge_of_le k d b' hdk]
      exact Or.inl rfl

/-- **kcut monotonicity (main asset):** `profileLT a b` descends to the k-cuts:
    either strictly ordered, or the cuts coincide. -/
lemma kcut_mono_of_profileLT {k : ℕ} {a b : List ℕ} (h : profileLT a b) :
    profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b := by
  unfold profileLT at h
  rcases h with hlex | ⟨heq, hgt⟩
  · -- divergence case
    have hla : (a.take (min a.length b.length)).length = min a.length b.length := by
      simp [List.length_take]
    have hlb : (b.take (min a.length b.length)).length = min a.length b.length := by
      simp [List.length_take]
    obtain ⟨t, x, y, ht, hpre, hxy, hd1, hd2⟩ :=
      list_lt_diverge hlex (hla.trans hlb.symm)
    have hta : List.take (min a.length b.length) a
        = List.take t (List.take (min a.length b.length) a)
          ++ x :: List.drop (t + 1) (List.take (min a.length b.length) a) := by
      have h1 : List.take (min a.length b.length) a
          = List.take t (List.take (min a.length b.length) a)
            ++ List.drop t (List.take (min a.length b.length) a) :=
        (List.take_append_drop t (List.take (min a.length b.length) a)).symm
      calc List.take (min a.length b.length) a
          = List.take t (List.take (min a.length b.length) a)
            ++ List.drop t (List.take (min a.length b.length) a) := h1
        _ = List.take t (List.take (min a.length b.length) a)
            ++ x :: List.drop (t + 1) (List.take (min a.length b.length) a) := by
              rw [hd1]
    have htb : List.take (min a.length b.length) b
        = List.take t (List.take (min a.length b.length) b)
          ++ y :: List.drop (t + 1) (List.take (min a.length b.length) b) := by
      have h1 : List.take (min a.length b.length) b
          = List.take t (List.take (min a.length b.length) b)
            ++ List.drop t (List.take (min a.length b.length) b) :=
        (List.take_append_drop t (List.take (min a.length b.length) b)).symm
      calc List.take (min a.length b.length) b
          = List.take t (List.take (min a.length b.length) b)
            ++ List.drop t (List.take (min a.length b.length) b) := h1
        _ = List.take t (List.take (min a.length b.length) b)
            ++ y :: List.drop (t + 1) (List.take (min a.length b.length) b) := by
              rw [hd2]
    have ha_split : a
        = List.take t (List.take (min a.length b.length) a)
          ++ x :: (List.drop (t + 1) (List.take (min a.length b.length) a)
            ++ List.drop (min a.length b.length) a) := by
      have h1 : a = List.take (min a.length b.length) a
          ++ List.drop (min a.length b.length) a :=
        (List.take_append_drop (min a.length b.length) a).symm
      calc a
          = List.take (min a.length b.length) a
            ++ List.drop (min a.length b.length) a := h1
        _ = List.take t (List.take (min a.length b.length) a)
            ++ x :: List.drop (t + 1) (List.take (min a.length b.length) a)
            ++ List.drop (min a.length b.length) a := by conv_lhs => rw [hta]
        _ = List.take t (List.take (min a.length b.length) a)
            ++ x :: (List.drop (t + 1) (List.take (min a.length b.length) a)
            ++ List.drop (min a.length b.length) a) := by
              rw [List.append_assoc]
              rfl
    have hb_split : b
        = List.take t (List.take (min a.length b.length) b)
          ++ y :: (List.drop (t + 1) (List.take (min a.length b.length) b)
            ++ List.drop (min a.length b.length) b) := by
      have h1 : b = List.take (min a.length b.length) b
          ++ List.drop (min a.length b.length) b :=
        (List.take_append_drop (min a.length b.length) b).symm
      calc b
          = List.take (min a.length b.length) b
            ++ List.drop (min a.length b.length) b := h1
        _ = List.take t (List.take (min a.length b.length) b)
            ++ y :: List.drop (t + 1) (List.take (min a.length b.length) b)
            ++ List.drop (min a.length b.length) b := by conv_lhs => rw [htb]
        _ = List.take t (List.take (min a.length b.length) b)
            ++ y :: (List.drop (t + 1) (List.take (min a.length b.length) b)
            ++ List.drop (min a.length b.length) b) := by
              rw [List.append_assoc]
              rfl
    have hkey : kcut k a = kcut k (List.take t (List.take (min a.length b.length) a)
        ++ x :: (List.drop (t + 1) (List.take (min a.length b.length) a)
          ++ List.drop (min a.length b.length) a)) := by
      conv_lhs => rw [ha_split]
    have hkey' : kcut k b = kcut k (List.take t (List.take (min a.length b.length) b)
        ++ y :: (List.drop (t + 1) (List.take (min a.length b.length) b)
          ++ List.drop (min a.length b.length) b)) := by
      conv_lhs => rw [hb_split]
    rw [hkey, hkey', hpre]
    exact Or.symm (kcut_mono_of_common_prefix_lt k
      (List.take t (List.take (min a.length b.length) b)) x y _ _ hxy)
  · -- prefix case: b = a.take |b|, |a| > |b|
    have hm : min a.length b.length = b.length := by omega
    have hb : b = List.take b.length a := by
      have heq' : List.take b.length a = List.take b.length b := by
        rw [← hm]; exact heq
      rw [heq', List.take_length]
    have hpre : b <+: a := by
      refine ⟨a.drop b.length, ?_⟩
      have key : ∀ (L : List ℕ) (n : ℕ), L = List.take n a → L ++ a.drop n = a := by
        intro L n hL
        rw [hL]
        exact List.take_append_drop n a
      exact key b b.length hb
    have hne : b ≠ a := by
      intro he'
      rw [he'] at hgt
      omega
    rcases kcut_mono_of_prefix k b a hpre hne with heq' | hlt'
    · exact Or.inr heq'.symm
    · exact Or.inl hlt'

/-- In a strictly-`<`-pairwise list, every element is ≤ the last element
    (sorted lists attain their maximum at the end). -/
lemma pairwise_lt_le_getLast {l : List ℕ} (h : l.Pairwise (· < ·)) :
    ∀ x ∈ l, x ≤ l.getLast?.getD 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a rest ih =>
    intro x hx
    simp only [List.pairwise_cons] at h
    obtain ⟨hall, hrest⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · cases rest with
      | nil => simp
      | cons b t =>
        have hmem_b : b ∈ b :: t := by simp
        have hab : x < b := hall b hmem_b
        have hle := ih hrest b hmem_b
        show x ≤ (b :: t).getLast?.getD 0
        omega
    · have hle := ih hrest x hx_rest
      obtain ⟨z, hz⟩ : ∃ z, rest.getLast? = some z := by
        cases rest with
        | nil => exact absurd hx_rest (by simp)
        | cons b t => exact ⟨t.getLast?.getD b, by simp [List.getLast?_cons]⟩
      rw [hz] at hle
      have hle' : x ≤ z := by simpa using hle
      have hEq : (a :: rest).getLast?.getD 0 = z := by
        rw [List.getLast?_cons, hz]
        simp
      omega

/-- `profileEqk` implies `kcutLast` equality (k-cuts are equal → last elements equal). -/
lemma kcutLast_eq_of_profileEqk {k : ℕ} {a b : List ℕ}
    (h : profileEqk k a b) : kcutLast k a = kcutLast k b := by
  rw [profileEqk] at h
  rw [kcutLast, kcutLast, h]

/-- Head of `dropWhile (· < k) p` is NOT `< k` (it's the first element not dropped). -/
lemma head_dropWhile_not_lt {k : ℕ} {p : List ℕ} {hd : ℕ} {tl : List ℕ}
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

/-- **k-cut membership below the boundary** (persistence route): on an
    increasing profile, every element `< k` lies inside the k-cut — the
    boundary `hd` of the dropWhile-part is the first `≥ k` rank, and the
    strictly increasing profile keeps everything after it above `hd`. -/
lemma kcut_mem_lt {k : ℕ} {p : List ℕ} (hp : p.Pairwise (· < ·))
    {r : ℕ} (hr_mem : r ∈ p) (hr_k : r < k) : r ∈ kcut k p := by
  have hsplit : p.takeWhile (· < k) ++ p.dropWhile (· < k) = p := by simp
  rw [← hsplit] at hr_mem
  show r ∈ p.takeWhile (· < k) ++
    (match p.dropWhile (· < k) with
     | [] => ([] : List ℕ)
     | h :: _ => [h])
  rcases List.mem_append.mp hr_mem with h_tw | h_drop
  · exact List.mem_append_left _ h_tw
  · cases hdrop : p.dropWhile (· < k) with
    | nil => simp [hdrop] at h_drop
    | cons hd_val tl =>
      rw [hdrop] at h_drop
      have hhd_ge : k ≤ hd_val := by
        have := head_dropWhile_not_lt (k := k) (p := p)
          (hd := hd_val) (tl := tl) hdrop
        omega
      rcases List.mem_cons.mp h_drop with rfl | h_tl
      · omega
      · -- r comes after hd_val in the increasing profile: hd_val < r
        have hsplit2 : p = p.takeWhile (· < k) ++ hd_val :: tl := by
          refine hsplit.symm.trans ?_
          rw [hdrop]
        have hdrop_eq : p.drop (p.takeWhile (· < k)).length = hd_val :: tl := by
          set n := (p.takeWhile (· < k)).length with hn_def
          rw [hsplit2, List.drop_append, hn_def]
          simp
        have hpw : (hd_val :: tl).Pairwise (· < ·) := by
          rw [← hdrop_eq]
          exact List.drop_pairwise _ p hp
        cases hpw with
        | cons hfor _ =>
          have : hd_val < r := hfor r h_tl
          omega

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
    push Not at hex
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

/-- **kcut is blind to ≥k tails (hmono ≥k seam, Case B helper):** if `p`
    already contains an element `≥ k`, then appending another one does not
    change the k-cut (the boundary is found inside `p` either way). -/
lemma kcut_append_ge_of_mem_ge {k r : ℕ} {p : List ℕ}
    (hmem : ∃ x ∈ p, k ≤ x) :
    kcut k (p ++ [r]) = kcut k p := by
  -- Decompose p = T ++ D with T = takeWhile (<k), D = dropWhile (<k) ≠ [].
  have hTD : p.takeWhile (· < k) ++ p.dropWhile (· < k) = p :=
    List.takeWhile_append_dropWhile
  -- Elements of takeWhile (<k) are < k; so the ≥k witness lives in D.
  have hD_ne : p.dropWhile (· < k) ≠ [] := by
    intro h0
    obtain ⟨x, hx_mem, hx_ge⟩ := hmem
    have hx_T_lt : ∀ y ∈ p.takeWhile (· < k), y < k := fun y hy =>
      decide_eq_true_iff.mp
        (List.mem_takeWhile_imp (p := fun z => decide (z < k)) (l := p) hy)
    have hx_in : x ∈ p.dropWhile (· < k) := by
      rw [← hTD] at hx_mem
      rcases List.mem_append.mp hx_mem with h | h
      · have hx_lt : x < k := decide_eq_true_iff.mp
          (List.mem_takeWhile_imp (p := fun z => decide (z < k)) (l := p) h)
        omega
      · exact h
    rw [h0] at hx_in
    simp at hx_in
  obtain ⟨hd, tl, hD_cons⟩ := List.exists_cons_of_ne_nil hD_ne
  have hhd_ge : k ≤ hd := by
    have := head_dropWhile_not_lt hD_cons
    omega
  -- takeWhile of the append stops at the same boundary.
  have h_take : (p ++ [r]).takeWhile (· < k) = p.takeWhile (· < k) := by
    rw [List.takeWhile_append]
    by_cases hall : (p.takeWhile (· < k)).length = p.length
    · exfalso
      have hlenD : p.dropWhile (· < k) = [] := by
        have hlen : (p.takeWhile (· < k)).length + (p.dropWhile (· < k)).length = p.length := by
          rw [← List.length_append]
          exact congrArg List.length hTD
        have h0 : (p.dropWhile (· < k)).length = 0 := by
          rw [hall] at hlen
          omega
        exact List.length_eq_zero_iff.mp h0
      exact hD_ne hlenD
    · simp [hall]
  -- dropWhile of the append extends D by [r] (D nonempty).
  have h_drop : (p ++ [r]).dropWhile (· < k) = p.dropWhile (· < k) ++ [r] := by
    rw [List.dropWhile_append]
    have hne : ¬ (p.dropWhile (· < k)).isEmpty := by
      intro hE
      rw [hD_cons] at hE
      simp at hE
    simp [hne]
  -- The RHS k-cut: boundary = hd.
  have h_rhs : kcut k p = p.takeWhile (· < k) ++ [hd] := by
    unfold kcut
    rw [hD_cons]
  rw [h_rhs]
  unfold kcut
  rw [h_take, h_drop, hD_cons]
  rfl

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
    simp [List.length_append,  List.take_length]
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
      | cons hd tl => simp []
    show kcut k (p ++ [r]) = kcut k p
    unfold kcut
    rw [h_take_app, h_drop_app]
    cases h : p.dropWhile (· < k) with
    | nil => exact absurd h h_drop
    | cons hd tl => simp []

/-- Appending an element `r < k` extends the k-cut's `takeWhile` block when
    the list had no boundary (cut grows by `[r]`) and leaves the cut
    unchanged otherwise (the scan stops before reaching the appended
    element). -/
lemma kcut_append_lt (k : ℕ) (r : ℕ) (p : List ℕ) (hr : r < k) :
    kcut k (p ++ [r]) =
      if p.dropWhile (· < k) = [] then kcut k p ++ [r] else kcut k p := by
  have hr1 : decide (r < k) = true := by simpa using hr
  induction p with
  | nil => simp [kcut, hr1]
  | cons x t ih =>
    rw [List.cons_append, kcut_cons]
    have hdw : (x :: t).dropWhile (· < k)
        = if x < k then t.dropWhile (· < k) else x :: t := by
      simp only [List.dropWhile_cons, decide_eq_true_eq]
    by_cases hxt : x < k
    · rw [if_pos hxt, hdw, if_pos hxt]
      by_cases htd : t.dropWhile (· < k) = []
      · rw [if_pos htd, ih, if_pos htd, kcut_cons, if_pos hxt, List.cons_append]
      · rw [if_neg htd, ih, if_neg htd, kcut_cons, if_pos hxt]
    · rw [if_neg hxt, kcut_cons, if_neg hxt]
      have hne : ¬ ((x :: t).dropWhile (· < k) = []) := by
        simp [hdw, if_neg hxt]
      rw [if_neg hne]

/-- Appending an element `r < k` never worsens the k-cut: either the cut
    grows by `[r]` (longer = better on the shared prefix) or the cut is
    unchanged (the appended element sits past the boundary).  The visit-case
    counterpart of `profileLEk_append_ge`. -/
lemma profileLEk_append_lt {k r : ℕ} {p : List ℕ} (hr : r < k) :
    profileLEk k (p ++ [r]) p := by
  simp only [profileLEk]
  rw [kcut_append_lt k r p hr]
  by_cases hd : p.dropWhile (· < k) = []
  · left
    simp only [profileLT]
    rw [if_pos hd]
    rw [List.length_append, List.length_singleton, min_eq_right (Nat.le_succ _),
      List.take_append, Nat.sub_self, List.take_zero, List.append_nil]
    right
    exact ⟨rfl, by simp⟩
  · right
    simp [hd]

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
lemma lex_append_last (l : List ℕ) {x y : ℕ} (h : x < y) :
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
/-- `profileLT (a :: t) [b]` whenever `a < b`: the common prefix has length 1
    and the single-element comparison decides. -/
lemma profileLT_cons_singleton {a b : ℕ} (t : List ℕ) (h : a < b) :
    profileLT (a :: t) [b] := by
  unfold profileLT
  have hmin : min (a :: t).length [b].length = 1 := by simp
  rw [hmin]
  left
  show (a :: t).take 1 < [b].take 1
  have h1 : (a :: t).take 1 = [a] := by simp
  have h2 : [b].take 1 = [b] := by simp
  rw [h1, h2]
  exact (List.lt_iff_lex_lt _ _).mpr ((List.lex_singleton_iff _ _).mpr h)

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
lemma profileLT_neq {a b : List ℕ} (h : profileLT a b) : a ≠ b := by
  intro hab; subst hab; exact profileLT_irrefl _ h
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
      simp []; exact hm.2 x hx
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
lemma kcut_append_eq_of_boundary (k : ℕ) (b suffix : List ℕ)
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


/-- Raw cut-comparison: `profileLT` or equality — the shape of `profileLEk`
    without the cut level (`profileLEk k a b` is definitionally
    `cutLE (kcut k a) (kcut k b)`). -/
private def cutLE (a b : List ℕ) : Prop := profileLT a b ∨ a = b

/-- A cons-list compares below `[]` (longer is better at the empty take). -/
private lemma cutLE_cons_nil (x : ℕ) (A : List ℕ) : cutLE (x :: A) [] := by
  refine Or.inl ?_
  unfold profileLT
  simp

/-- `profileLT` against the empty list is impossible (the empty take is
    equal, and the longer side is the other one). -/
private lemma not_profileLT_nil (T : List ℕ) : ¬ profileLT [] T := by
  unfold profileLT
  simp

/-- A singleton compares below a cons-list iff its head is smaller: forwards
    by asymmetry against `profileLT_cons_singleton` (and the equal-head case
    reducing to the impossible `profileLT [] T`), backwards by
    `profileLT_of_head_lt`. -/
private lemma profileLT_singleton_cons_iff (x w : ℕ) (T : List ℕ) :
    profileLT [x] (w :: T) ↔ x < w := by
  constructor
  · intro h
    by_cases hlt : x < w
    · exact hlt
    · exfalso
      rcases Nat.lt_or_ge w x with hw | hge
      · exact profileLT_asymm h (profileLT_cons_singleton T hw)
      · have hx : x = w := by omega
        subst hx
        exact not_profileLT_nil T ((profileLT_cons_iff x [] T).mp h)
  · intro h
    exact profileLT_of_head_lt h [] T

/-- Head case analysis: a comparison between two cons-lists either orders the
    heads strictly, or (with equal heads) reduces to the tails. -/
private lemma cutLE_cons_cons {x y : ℕ} {A B : List ℕ}
    (h : cutLE (x :: A) (y :: B)) : x < y ∨ (x = y ∧ cutLE A B) := by
  unfold cutLE at h
  rcases h with hlt | heq
  · by_cases hxy : x = y
    · subst hxy
      exact Or.inr ⟨rfl, Or.inl ((profileLT_cons_iff x A B).mp hlt)⟩
    · rcases Nat.lt_or_ge x y with hlt' | hge
      · exact Or.inl hlt'
      · exfalso
        have hylt : y < x := by omega
        exact profileLT_asymm hlt (profileLT_of_head_lt hylt B A)
  · injection heq with hxy hAB
    exact Or.inr ⟨hxy, Or.inr hAB⟩

/-- Equal heads cancel in the raw cut-comparison. -/
private lemma cutLE_cons_iff_self (x : ℕ) (A B : List ℕ) :
    cutLE (x :: A) (x :: B) ↔ cutLE A B := by
  unfold cutLE
  constructor
  · rintro (hlt | heq)
    · exact Or.inl ((profileLT_cons_iff x A B).mp hlt)
    · injection heq with _ hAB
      exact Or.inr hAB
  · rintro (hlt | heq)
    · exact Or.inl ((profileLT_cons_iff x A B).mpr hlt)
    · exact Or.inr (by rw [heq])

/-- A singleton comparison passes to prefixes: `cutLE [x] Z` and `W <+: Z`
    imply `cutLE [x] W`. -/
private lemma cutLE_singleton_prefix {x : ℕ} {W Z : List ℕ}
    (hp : W <+: Z) (h : cutLE [x] Z) : cutLE [x] W := by
  obtain ⟨t, rfl⟩ := hp
  match W, t with
  | [], _ => exact cutLE_cons_nil x []
  | w :: ws, [] =>
    rw [List.append_nil] at h
    exact h
  | w :: ws, u :: ts =>
    rcases h with hlt | heq
    · have hlt' : profileLT [x] (w :: (ws ++ u :: ts)) := hlt
      have hxw : x < w := (profileLT_singleton_cons_iff x w (ws ++ u :: ts)).mp hlt'
      exact Or.inl ((profileLT_singleton_cons_iff x w ws).mpr hxw)
    · exfalso
      have hlen : ([x] : List ℕ).length = ((w :: ws) ++ u :: ts).length := by rw [heq]
      rw [List.length_singleton, List.length_append, List.length_cons,
          List.length_cons] at hlen
      omega

/-- **Level-passing** (thesis det:1500–1503): comparing profiles at a larger
    cut level implies the comparison at any smaller level — the smaller cut is
    a prefix of the larger one ("if one sequence is not lexicographically
    larger than the other, clearly this also applies to their prefixes").
    Unconditional: pure list algebra on the k-cuts. -/
lemma profileLEk_mono_level {k k' : ℕ} (h : k ≤ k') {a b : List ℕ}
    (hle : profileLEk k' a b) : profileLEk k a b := by
  induction a generalizing b with
  | nil =>
    unfold profileLEk at hle
    rw [show kcut k' ([] : List ℕ) = [] from by simp [kcut]] at hle
    rcases hle with hlt | heq
    · exact absurd hlt (not_profileLT_nil _)
    · cases hb : b with
      | nil =>
        unfold profileLEk
        exact Or.inr rfl
      | cons y b' =>
        exfalso
        subst hb
        rw [kcut_cons] at heq
        by_cases hy : y < k' <;> simp [hy] at heq
  | cons x a' ih =>
    unfold profileLEk at hle ⊢
    rw [kcut_cons] at hle ⊢
    rcases Nat.lt_or_ge x k with hx | hx
    · -- x < k ⟹ x < k': both a-cuts are cons-shaped
      have hx' : x < k' := Nat.lt_of_lt_of_le hx h
      rw [if_pos hx]
      rw [if_pos hx'] at hle
      cases b with
      | nil =>
        rw [show kcut k' ([] : List ℕ) = [] from by simp [kcut]] at hle
        rw [show kcut k ([] : List ℕ) = [] from by simp [kcut]]
        exact cutLE_cons_nil x (kcut k a')
      | cons y b' =>
        rw [kcut_cons] at hle
        rcases Nat.lt_or_ge y k' with hy | hy
        · rw [if_pos hy] at hle
          rcases cutLE_cons_cons hle with hxy | ⟨rxy, htail⟩
          · rw [kcut_cons]
            rcases Nat.lt_or_ge y k with hyk | hyk
            · rw [if_pos hyk]
              exact Or.inl (profileLT_of_head_lt hxy _ _)
            · rw [if_neg (Nat.not_lt.mpr hyk)]
              exact Or.inl (profileLT_cons_singleton _ hxy)
          · subst rxy
            have hIH := ih htail
            rw [kcut_cons, if_pos hx]
            exact (cutLE_cons_iff_self x (kcut k a') (kcut k b')).mpr hIH
        · -- y ≥ k': the b-cut at both levels is the singleton [y]
          have hnk : ¬(y < k) := Nat.not_lt.mpr (Nat.le_trans h hy)
          rw [kcut_cons, if_neg hnk]
          rw [if_neg (Nat.not_lt.mpr hy)] at hle
          rcases cutLE_cons_cons hle with hxy | ⟨rxy, htail⟩
          · exact Or.inl (profileLT_cons_singleton _ hxy)
          · omega
    · -- x ≥ k: the a-cut at level k is the singleton [x]
      have hnk : ¬(x < k) := Nat.not_lt.mpr hx
      rw [if_neg hnk]
      rcases Nat.lt_or_ge x k' with hx' | hx'
      · rw [if_pos hx'] at hle
        cases b with
        | nil =>
          rw [show kcut k' ([] : List ℕ) = [] from by simp [kcut]] at hle
          rw [show kcut k ([] : List ℕ) = [] from by simp [kcut]]
          exact cutLE_cons_nil x []
        | cons y b' =>
          rw [kcut_cons] at hle
          rcases Nat.lt_or_ge y k' with hy | hy
          · rw [if_pos hy] at hle
            rcases cutLE_cons_cons hle with hxy | ⟨rxy, htail⟩
            · rw [kcut_cons]
              rcases Nat.lt_or_ge y k with hyk | hyk
              · rw [if_pos hyk]
                exact Or.inl ((profileLT_singleton_cons_iff x y _).mpr hxy)
              · rw [if_neg (Nat.not_lt.mpr hyk)]
                exact Or.inl (profileLT_singleton.mpr hxy)
            · subst rxy
              rw [kcut_cons, if_neg hnk]
              exact Or.inr rfl
          · rw [if_neg (Nat.not_lt.mpr hy)] at hle
            rcases cutLE_cons_cons hle with hxy | ⟨rxy, htail⟩
            · rw [kcut_cons, if_neg (Nat.not_lt.mpr (Nat.le_trans h hy))]
              exact Or.inl (profileLT_singleton.mpr hxy)
            · subst rxy
              rw [kcut_cons, if_neg hnk]
              exact Or.inr rfl
      · -- x ≥ k': hle only says cutLE [x] (kcut k' b); pass to the smaller cut
        rw [if_neg (Nat.not_lt.mpr hx')] at hle
        exact cutLE_singleton_prefix (kcut_prefix_of_le k k' b h) hle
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
          by_contra h'; push Not at h'; exact hpa (by simpa)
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
      push Not at hb_ge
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

/-! ### Append/Lex helpers for the ≥k parent case -/

/-- Lex with equal-length left sides is preserved when appending arbitrary
    tails to both sides. -/
lemma lex_app_left_of_lex_length {α : Type*} [LinearOrder α] {X Z : List α}
    (h : List.Lex (α := α) (· < ·) X Z) (hlen : X.length = Z.length)
    (l₁ l₂ : List α) : List.Lex (α := α) (· < ·) (X ++ l₁) (Z ++ l₂) := by
  revert hlen
  induction h with
  | nil =>
    intro hlen
    cases Z with
    | nil => exact absurd hlen (by simp)
    | cons z zs => simp at hlen
  | rel hlt => intro _; exact List.Lex.rel hlt
  | cons _ h_ih =>
    intro hlen
    refine List.Lex.cons (h_ih ?_)
    simp only [List.length_cons] at hlen
    omega

/-- Lex is preserved when prepending a common prefix. -/
lemma lex_app_right_of_lex {α : Type*} [LinearOrder α] {a b : List α}
    (h : List.Lex (α := α) (· < ·) a b) (t : List α) :
    List.Lex (α := α) (· < ·) (t ++ a) (t ++ b) := by
  induction t with
  | nil => simpa using h
  | cons u t ih => exact List.Lex.cons ih

/-- `kcut k p = p` when every element of `p` is `< k`. -/
lemma kcut_of_all_lt {k : ℕ} {p : List ℕ} (h : ∀ x ∈ p, x < k) : kcut k p = p := by
  have hT : p.takeWhile (· < k) = p :=
    List.takeWhile_eq_self_iff.mpr
      (fun x hx => decide_eq_true_iff.mpr (h x hx))
  have hD : p.dropWhile (· < k) = [] :=
    List.dropWhile_eq_nil_iff.mpr
      (fun x hx => decide_eq_true_iff.mpr (h x hx))
  unfold kcut
  rw [hT, hD]
  simp

/-- The `<k`-takeWhile of `A ++ [r]` is `A` when `A` is all-`<k` and `r ≥ k`. -/
lemma takeWhile_append_ge {k r : ℕ} {A : List ℕ}
    (hA : ∀ x ∈ A, x < k) (hr : k ≤ r) :
    (A ++ [r]).takeWhile (· < k) = A := by
  induction A with
  | nil =>
    have hr' : ¬(r < k) := Nat.not_lt.mpr hr
    simp [hr']
  | cons a t ih =>
    have hdec : decide ((a : ℕ) < k) = true := decide_eq_true_iff.mpr (hA a (by simp))
    rw [List.cons_append, List.takeWhile_cons, hdec, if_pos rfl,
      ih (fun x hx => hA x (by simp [hx]))]

/-- `kcut k (A ++ [r]) = A ++ [r]` when `A` is all-`<k` and `r ≥ k`. -/
lemma kcut_append_boundary {k r : ℕ} {A : List ℕ}
    (hA : ∀ x ∈ A, x < k) (hr : k ≤ r) : kcut k (A ++ [r]) = A ++ [r] := by
  have htake := takeWhile_append_ge hA hr
  have hTD := List.takeWhile_append_dropWhile (p := fun x => decide (x < k)) (l := A ++ [r])
  rw [htake] at hTD
  have hdrop : (A ++ [r]).dropWhile (· < k) = [r] := by
    have h1 : A ++ (A ++ [r]).dropWhile (· < k) = A ++ [r] := hTD
    exact List.append_right_injective _ h1
  unfold kcut
  rw [htake, hdrop]

/-- The `<k`-takeWhile of `A ++ (r :: rest)` is `A` when `A` is all-`<k` and
    `r ≥ k` (the takeWhile stops at `r` regardless of `rest`). -/
lemma takeWhile_append_ge_cons {k r : ℕ} (rest : List ℕ) {A : List ℕ}
    (hA : ∀ x ∈ A, x < k) (hr : k ≤ r) :
    (A ++ (r :: rest)).takeWhile (· < k) = A := by
  induction A with
  | nil =>
    have hr' : ¬(r < k) := Nat.not_lt.mpr hr
    simp [hr']
  | cons a t ih =>
    have hdec : decide ((a : ℕ) < k) = true := decide_eq_true_iff.mpr (hA a (by simp))
    rw [List.cons_append, List.takeWhile_cons, hdec, if_pos rfl,
      ih (fun x hx => hA x (by simp [hx]))]

/-- Generalized boundary k-cut: `kcut k (A ++ (r :: rest)) = A ++ [r]` when
    `A` is all-`<k` and `r ≥ k` (the first `≥k` element is the boundary `r`;
    the remaining `rest` is ignored). Needed for the old-side chain
    decomposition `chain = (<k segment) ++ (boundary :: rest)`. -/
lemma kcut_append_ge_cons {k r : ℕ} (rest : List ℕ) {A : List ℕ}
    (hA : ∀ x ∈ A, x < k) (hr : k ≤ r) :
    kcut k (A ++ (r :: rest)) = A ++ [r] := by
  have htake := takeWhile_append_ge_cons rest hA hr
  have hTD := List.takeWhile_append_dropWhile (p := fun x => decide (x < k))
    (l := A ++ (r :: rest))
  rw [htake] at hTD
  have hdrop : (A ++ (r :: rest)).dropWhile (· < k) = r :: rest := by
    have h1 : A ++ (A ++ (r :: rest)).dropWhile (· < k) = A ++ (r :: rest) := hTD
    exact List.append_right_injective _ h1
  unfold kcut
  rw [htake, hdrop]

/-- The k-cut of a list starting with `h` still starts with `h` (the head is
    either taken by the `<k` prefix or is the ≥k boundary). -/
lemma kcut_cons_head {k h : ℕ} (t : List ℕ) :
    ∃ t' : List ℕ, kcut k (h :: t) = h :: t' := by
  unfold kcut
  by_cases hh : h < k
  · have hd : decide (h < k) = true := by simp [hh]
    simp only [List.takeWhile_cons,  List.dropWhile_cons, hd]
    exact ⟨_, rfl⟩
  · have hd : decide (h < k) = false := by simp; omega
    simp only [List.takeWhile_cons,  List.dropWhile_cons, hd]
    exact ⟨[], by simp⟩

/-- The k-cut of a list whose head is `≥ k` is the singleton of that head. -/
lemma kcut_cons_ge {k h : ℕ} (t : List ℕ) (hk : k ≤ h) :
    kcut k (h :: t) = [h] := by
  have hd : decide (h < k) = false := by simp; omega
  unfold kcut
  simp only [List.takeWhile_cons,  List.dropWhile_cons, hd]
  simp

/-- Same length + Lex implies `profileLT`. -/
lemma profileLT_of_lex_of_length_eq {a b : List ℕ}
    (hlex : List.Lex (· < ·) a b) (hlen : a.length = b.length) : profileLT a b := by
  have h1 : min a.length b.length = a.length := min_eq_left hlen.le
  have h2 : List.take a.length a = a := List.take_length
  have h3 : List.take a.length b = b := by rw [hlen]; exact List.take_length
  unfold profileLT
  simp only [h1, h2, h3]
  exact Or.inl hlex

/-- Divergent-prefix append: if `X` and `Y` have equal length and
    `profileLT X Y`, then `profileLT (X ++ [r₁]) (Y ++ [r₂])` for ANY boundary
    ranks `r₁ r₂` — the lex divergence lies strictly inside the common
    prefix, so the appended elements never matter. Case B's `<k`-prefixes
    diverge exactly here (the equal-boundary route is the other case). -/
lemma profileLT_append_diff_suffix {X Y : List ℕ} {r₁ r₂ : ℕ}
    (hlen : X.length = Y.length) (h : profileLT X Y) :
    profileLT (X ++ [r₁]) (Y ++ [r₂]) := by
  have hlex : List.Lex (· < ·) X Y := by
    simp only [profileLT] at h
    rcases h with h1 | ⟨_, h3⟩
    · have hmin : min X.length Y.length = X.length := min_eq_left hlen.le
      rw [hmin, List.take_length] at h1
      have hYtake : Y.take X.length = Y := by rw [hlen]; exact List.take_length
      rw [hYtake] at h1
      exact (List.lt_iff_lex_lt X Y).mp h1
    · omega
  have hlen' : (X ++ [r₁]).length = (Y ++ [r₂]).length := by simp [List.length_append, hlen]
  exact profileLT_of_lex_of_length_eq (List.Lex.append_both hlex hlen [r₁] [r₂]) hlen'

/-- Appending a strictly smaller last element to a common prefix is `profileLT`. -/
lemma profileLT_append_lt_last {A : List ℕ} {x y : ℕ} (hxy : x < y) :
    profileLT (A ++ [x]) (A ++ [y]) := by
  refine profileLT_of_lex_of_length_eq
    (lex_app_right_of_lex (List.Lex.rel hxy) A) ?_
  simp [List.length_append]

/-- `l.take n = l` when `n ≥ |l|`. -/
private lemma take_all_of_ge {l : List ℕ} {n : ℕ} (h : l.length ≤ n) : l.take n = l := by
  have h1 := List.take_append_drop n l
  rw [List.drop_eq_nil_of_le h, List.append_nil] at h1
  exact h1

/-- `l.take (m+1) = l.take m ++ [l[m]]` when `m < |l|`. -/
private lemma take_succ_get {l : List ℕ} {m : ℕ} (h : m < l.length) :
    l.take (m + 1) = l.take m ++ [l[m]] := by
  have h1 : l[m]? = some (l[m]'h) := List.getElem?_eq_getElem h
  rw [List.take_add_one, h1, Option.toList_some]

/-- **Boundary-append comparison:** if `X` and `Y` are all-`<k` lists, `r₁, r₂ ≥ k`,
    the chain comparison is `profileLT X Y ∨ X = Y`, and `r₁ ≤ r₂`, then
    `profileLT (X ++ [r₁]) (Y ++ [r₂]) ∨ (X ++ [r₁]) = (Y ++ [r₂])`. -/
lemma profileLT_append_boundaries {k : ℕ} {X Y : List ℕ} {r₁ r₂ : ℕ}
    (hX : ∀ x ∈ X, x < k) (_hY : ∀ y ∈ Y, y < k)
    (_hr₁ : k ≤ r₁) (hr₂ : k ≤ r₂)
    (hchain : profileLT X Y ∨ X = Y)
    (hr₁r₂ : r₁ ≤ r₂) :
    profileLT (X ++ [r₁]) (Y ++ [r₂]) ∨ (X ++ [r₁]) = (Y ++ [r₂]) := by
  rcases hchain with hlt | heq
  · -- the chains are strictly ordered: compare the (m+1)-prefixes
    simp only [profileLT] at hlt
    rcases hlt with h1 | h2
    · -- Form 1: X.take m < Y.take m
      rcases Nat.le_total X.length Y.length with hXY | hYX
      · -- |X| ≤ |Y|: m = |X|
        have hmeq : min X.length Y.length = X.length := Nat.min_eq_left hXY
        rw [hmeq] at h1
        rw [List.take_length] at h1
        -- h1 : X < Y.take |X|
        by_cases hYe : Y.length = X.length
        · -- equal lengths: both takes are the full appends
          have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
          have hL2 : (Y ++ [r₂]).length = Y.length + 1 := by simp [List.length_append]
          have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = X.length + 1 := by
            rw [hL1, hL2]; omega
          have htakeX : (X ++ [r₁]).take (X.length + 1) = X ++ [r₁] :=
            take_all_of_ge (by rw [hL1])
          have htakeY : (Y ++ [r₂]).take (X.length + 1) = Y ++ [r₂] :=
            take_all_of_ge (by rw [hL2, hYe])
          have hYtake_eq : Y.take X.length = Y := by
            rw [show X.length = Y.length from hYe.symm, List.take_length]
          rw [hYtake_eq] at h1
          refine Or.inl ?_
          show List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
            (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
              (X ++ [r₁]).length > (Y ++ [r₂]).length)
          rw [hmin', htakeX, htakeY]
          exact Or.inl (lex_app_left_of_lex_length h1 hYe.symm [r₁] [r₂])
        · -- |Y| > |X|: the second take is Y.take |X| ++ [Y[|X|]]
          have hYgt : X.length < Y.length := by omega
          have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
          have hL2 : (Y ++ [r₂]).length = Y.length + 1 := by simp [List.length_append]
          have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = X.length + 1 := by
            rw [hL1, hL2]; omega
          have htakeX : (X ++ [r₁]).take (X.length + 1) = X ++ [r₁] :=
            take_all_of_ge (by rw [hL1])
          have htakeY : (Y ++ [r₂]).take (X.length + 1)
              = Y.take X.length ++ [Y[X.length]] := by
            rw [List.take_append, take_succ_get hYgt]
            have h0 : [r₂].take (X.length + 1 - Y.length) = [] := by
              have hsub : X.length + 1 - Y.length = 0 := by omega
              simp [hsub]
            rw [h0, List.append_nil]
          refine Or.inl ?_
          show List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
            (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
              (X ++ [r₁]).length > (Y ++ [r₂]).length)
          rw [hmin', htakeX, htakeY]
          exact Or.inl (lex_app_left_of_lex_length h1 (by
            have h := List.length_take (i := X.length) (l := Y)
            omega) [r₁] [Y[X.length]])
      · -- |Y| ≤ |X|: m = |Y|, the second take is Y ++ [r₂]
        have hmeq : min X.length Y.length = Y.length := Nat.min_eq_right hYX
        rw [hmeq] at h1
        rw [List.take_length] at h1
        -- h1 : X.take |Y| < Y
        have hL2 : (Y ++ [r₂]).length = Y.length + 1 := by simp [List.length_append]
        have htakeY : (Y ++ [r₂]).take (Y.length + 1) = Y ++ [r₂] :=
          take_all_of_ge (by rw [hL2])
        by_cases hXe : X.length = Y.length
        · -- |X| = |Y|: X.take |Y| = X, both takes are the full appends
          have hXfull : X.take Y.length = X := by
            rw [show Y.length = X.length from hXe.symm, List.take_length]
          rw [hXfull] at h1
          -- h1 : X < Y
          have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
          have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = Y.length + 1 := by
            rw [hL1, hL2, hXe]; omega
          have htakeX : (X ++ [r₁]).take (Y.length + 1) = X ++ [r₁] :=
            take_all_of_ge (by rw [hL1, hXe])
          refine Or.inl ?_
          show List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
            (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
              (X ++ [r₁]).length > (Y ++ [r₂]).length)
          rw [hmin', htakeX, htakeY]
          exact Or.inl (lex_app_left_of_lex_length h1 hXe [r₁] [r₂])
        · -- |Y| < |X|: the first take is X.take |Y| ++ [X[|Y|]]
          have hYlt : Y.length < X.length := Nat.lt_of_le_of_ne hYX (fun h => hXe h.symm)
          have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
          have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = Y.length + 1 := by
            rw [hL1, hL2]; omega
          have htakeX : (X ++ [r₁]).take (Y.length + 1)
              = X.take Y.length ++ [X[Y.length]] := by
            rw [List.take_append, take_succ_get hYlt]
            have h0 : [r₁].take (Y.length + 1 - X.length) = [] := by
              have hsub : Y.length + 1 - X.length = 0 := by omega
              simp [hsub]
            rw [h0, List.append_nil]
          refine Or.inl ?_
          show List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
            (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
              (X ++ [r₁]).length > (Y ++ [r₂]).length)
          rw [hmin', htakeX, htakeY]
          exact Or.inl (lex_app_left_of_lex_length h1 (by
            have h := List.length_take (i := Y.length) (l := X)
            omega) [X[Y.length]] [r₂])
    · -- Form 2: X.take m = Y.take m ∧ |X| > |Y|
      obtain ⟨htake_eq, hlen_gt⟩ := h2
      have hYlt : Y.length < X.length := hlen_gt
      have hYle : Y.length ≤ X.length := Nat.le_of_lt hYlt
      have hmeq : min X.length Y.length = Y.length := Nat.min_eq_right hYle
      have hXtake_eq : X.take Y.length = Y := by
        rw [← hmeq, htake_eq, hmeq]
        exact List.take_length
      have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
      have hL2 : (Y ++ [r₂]).length = Y.length + 1 := by simp [List.length_append]
      have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = Y.length + 1 := by
        rw [hL1, hL2]; omega
      have htakeX : (X ++ [r₁]).take (Y.length + 1) = Y ++ [X[Y.length]] := by
        rw [List.take_append, take_succ_get hYlt, hXtake_eq]
        have h0 : [r₁].take (Y.length + 1 - X.length) = [] := by
          have hsub : Y.length + 1 - X.length = 0 := by omega
          simp [hsub]
        rw [h0, List.append_nil]
      have htakeY : (Y ++ [r₂]).take (Y.length + 1) = Y ++ [r₂] :=
        take_all_of_ge (by rw [hL2])
      refine Or.inl ?_
      show List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
          < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
        (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
          = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
          (X ++ [r₁]).length > (Y ++ [r₂]).length)
      rw [hmin', htakeX, htakeY]
      exact Or.inl (lex_app_right_of_lex (List.Lex.rel (by
        have hmem : X[Y.length] ∈ X := List.getElem_mem _
        have hlt2 : X[Y.length] < k := hX _ hmem
        omega)) Y)
  · -- X = Y: compare the appended boundary ranks
    rw [heq]
    rcases Nat.lt_trichotomy r₁ r₂ with h | h | h
    · exact Or.inl (profileLT_append_lt_last h)
    · exact Or.inr (by rw [h])
    · exact absurd (by omega) (Nat.not_lt.mpr hr₁r₂)

/-- `profileLT` respects rewriting both sides. -/
lemma profileLT_congr {a b a' b' : List ℕ} (h1 : a = a') (h2 : b = b')
    (h : profileLT a b) : profileLT a' b' := by
  rw [← h1, ← h2]; exact h

/-! ## The level-passing lemma (route (b), WP-D crutch analysis) -/

/-- **The takeWhile block is the take of its own length:** `p.take n` with
    `n := (p.takeWhile (· < k)).length` equals the takeWhile block. -/
lemma takeWhile_eq_take_self (k : ℕ) (p : List ℕ) :
    p.takeWhile (· < k) = p.take ((p.takeWhile (· < k)).length) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    by_cases hx : x < k
    · have h1 : (x :: p).takeWhile (· < k) = x :: p.takeWhile (· < k) := by
        simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hx]
        exact if_pos trivial
      have h2 : ((x :: p).takeWhile (· < k)).length
          = (p.takeWhile (· < k)).length + 1 := by
        rw [h1]; rfl
      rw [h2, h1]
      show x :: p.takeWhile (· < k)
          = x :: p.take ((p.takeWhile (· < k)).length)
      exact congrArg (fun l => x :: l) ih
    · have h1 : (x :: p).takeWhile (· < k) = [] := by
        simp only [List.takeWhile_cons, decide_eq_false_iff_not.mpr hx]
        exact if_neg Bool.false_ne_true
      rw [h1]
      rfl

/-- **The takeWhile stops at its length:** if the k-block of `p` is shorter
    than `p` itself, then the entry of `p` at the block's length is NOT
    `< k` (it is the first ≥ k entry — the boundary that stopped the
    block). -/
lemma takeWhile_stop (k : ℕ) (p : List ℕ)
    (hlen : (p.takeWhile (· < k)).length < p.length) :
    ¬ (p[(p.takeWhile (· < k)).length] < k) := by
  induction p with
  | nil => simp at hlen
  | cons x p ih =>
    by_cases hx : x < k
    · intro hcon
      have htw : (x :: p).takeWhile (· < k) = x :: p.takeWhile (· < k) := by
        simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hx]
        exact if_pos trivial
      have hidx : ((x :: p).takeWhile (· < k)).length
          = (p.takeWhile (· < k)).length + 1 := by
        rw [htw]; rfl
      have hmem_lt : (p.takeWhile (· < k)).length < p.length := by
        have h2 := hlen
        rw [hidx] at h2
        have h3 : (x :: p).length = p.length + 1 := rfl
        omega
      -- hcon's value, abstracted through the proof-free ?-form
      obtain ⟨v, hv, hvlt⟩ : ∃ v : ℕ,
          (x :: p)[((x :: p).takeWhile (· < k)).length]? = some v ∧ v < k :=
        ⟨(x :: p)[((x :: p).takeWhile (· < k)).length],
          List.getElem?_eq_getElem hlen, hcon⟩
      have hv2 : p[(p.takeWhile (· < k)).length]? = some v := by
        have h1 : (x :: p)[((x :: p).takeWhile (· < k)).length]?
            = (x :: p)[(p.takeWhile (· < k)).length + 1]? := by rw [hidx]
        rw [h1, List.getElem?_cons_succ] at hv
        exact hv
      have hp : p[(p.takeWhile (· < k)).length] < k := by
        have h := List.getElem?_eq_getElem (i := (p.takeWhile (· < k)).length)
          (h := hmem_lt)
        rw [hv2] at h
        have heq : v = p[(p.takeWhile (· < k)).length] := by
          rw [Option.some.injEq] at h
          exact h
        exact heq ▸ hvlt
      exact ih hmem_lt hp
    · intro hcon
      have htw : (x :: p).takeWhile (· < k) = [] := by
        simp only [List.takeWhile_cons, decide_eq_false_iff_not.mpr hx]
        exact if_neg Bool.false_ne_true
      have hidx0 : ((x :: p).takeWhile (· < k)).length = 0 := by
        rw [htw]; rfl
      obtain ⟨v, hv, hvlt⟩ : ∃ v : ℕ,
          (x :: p)[((x :: p).takeWhile (· < k)).length]? = some v ∧ v < k :=
        ⟨(x :: p)[((x :: p).takeWhile (· < k)).length],
          List.getElem?_eq_getElem hlen, hcon⟩
      rw [hidx0, List.getElem?_cons_zero] at hv
      exact hx (by
        have hxv : x = v := by rw [Option.some.injEq] at hv; exact hv
        rw [hxv]
        exact hvlt)

/-- **The takeWhile agreement transport (Lemma A of the level-passing
    decomposition):** if `a` and `b` agree on their first `j` entries and
    `a`'s k-block ends strictly before `j`, then the k-blocks of `a` and `b`
    are equal.  `a`'s block sits inside the agreement prefix (so it equals
    `b.take nka`); `b`'s boundary value (≥ k, carried by the agreement)
    pins `b`'s block to the same length. -/
lemma takeWhile_eq_of_agree_of_lt (k j : ℕ) (a b : List ℕ)
    (hagree : a.take j = b.take j)
    (hna : (a.takeWhile (· < k)).length < j) :
    a.takeWhile (· < k) = b.takeWhile (· < k) := by
  have hna' : (a.takeWhile (· < k)).length ≤ j := Nat.le_of_lt hna
  have htw_a : a.takeWhile (· < k) = a.take ((a.takeWhile (· < k)).length) :=
    takeWhile_eq_take_self k a
  have htw_b : b.takeWhile (· < k) = b.take ((b.takeWhile (· < k)).length) :=
    takeWhile_eq_take_self k b
  have hlena : (a.takeWhile (· < k)).length ≤ a.length := by
    have h1 := congrArg List.length htw_a
    have h2 := List.length_take (i := (a.takeWhile (· < k)).length) (l := a)
    omega
  have hlenb : (b.takeWhile (· < k)).length ≤ b.length := by
    have h1 := congrArg List.length htw_b
    have h2 := List.length_take (i := (b.takeWhile (· < k)).length) (l := b)
    omega
  -- the transport: a's block = b.take nka
  have hmin1 : (a.take j).take ((a.takeWhile (· < k)).length)
      = a.take ((a.takeWhile (· < k)).length) := by
    rw [List.take_take, Nat.min_eq_left hna']
  have hmin2 : (b.take j).take ((a.takeWhile (· < k)).length)
      = b.take ((a.takeWhile (· < k)).length) := by
    rw [List.take_take, Nat.min_eq_left hna']
  have hstep3 : a.takeWhile (· < k) = b.take ((a.takeWhile (· < k)).length) := by
    calc a.takeWhile (· < k) = a.take ((a.takeWhile (· < k)).length) := htw_a
      _ = (a.take j).take ((a.takeWhile (· < k)).length) := hmin1.symm
      _ = (b.take j).take ((a.takeWhile (· < k)).length) := by rw [hagree]
      _ = b.take ((a.takeWhile (· < k)).length) := hmin2
  rcases Nat.lt_trichotomy ((b.takeWhile (· < k)).length)
      ((a.takeWhile (· < k)).length) with hlt | heq | hgt
  · -- nkb < nka
    rcases Nat.lt_or_ge b.length ((a.takeWhile (· < k)).length) with hbl | hble
    · -- nka > b.length: b's block is all of b, hence equals a's block
      have hclamp : b.take ((a.takeWhile (· < k)).length) = b := by
        have h1 := List.length_take (i := (a.takeWhile (· < k)).length) (l := b)
        have h2 : (b.take ((a.takeWhile (· < k)).length)).take b.length
            = b.take (min b.length ((a.takeWhile (· < k)).length)) := List.take_take
        rw [Nat.min_eq_left (Nat.le_of_lt hbl)] at h2
        rw [List.take_length] at h2
        have h3 : b.length = (b.take ((a.takeWhile (· < k)).length)).length := by
          rw [h1]; omega
        rw [h3] at h2
        rw [List.take_length] at h2
        exact h2
      have haw : a.takeWhile (· < k) = b := hstep3.trans hclamp
      have hall : ∀ x ∈ b, decide (x < k) = true := by
        intro x hx
        rw [← haw] at hx
        exact List.mem_takeWhile_imp (p := fun z => decide (z < k)) hx
      have hbw : b.takeWhile (· < k) = b := List.takeWhile_eq_self_iff.mpr hall
      rw [hbw]
      exact haw
    · -- nka ≤ b.length: b's boundary at nkb sits inside a's block — contra
      have hb_lt : (b.takeWhile (· < k)).length < b.length := by omega
      have hstop := takeWhile_stop k b hb_lt
      have hbound : (b.takeWhile (· < k)).length
          < (b.take ((a.takeWhile (· < k)).length)).length := by
        have h1 := List.length_take (i := (a.takeWhile (· < k)).length) (l := b)
        omega
      have hbmem : b[(b.takeWhile (· < k)).length] < k := by
        have hmem : b[(b.takeWhile (· < k)).length] ∈ a.takeWhile (· < k) := by
          rw [hstep3]
          have h1 : b[(b.takeWhile (· < k)).length]
              = (b.take ((a.takeWhile (· < k)).length))[(b.takeWhile (· < k)).length] := by
            rw [List.getElem_take]
          rw [h1]
          exact List.getElem_mem hbound
        exact absurd (decide_eq_true_iff.mp
          (List.mem_takeWhile_imp (p := fun z => decide (z < k)) hmem)) hstop
      exact absurd hbmem hstop
  · -- nka = nkb
    rw [htw_b, heq]
    exact hstep3
  · -- nka < nkb
    rcases Nat.lt_or_ge ((a.takeWhile (· < k)).length) a.length with hlt_a | hge_a
    · -- a's boundary at nka
      have hstop := takeWhile_stop k a hlt_a
      have hblen : (a.takeWhile (· < k)).length < b.length := by omega
      have hlen_atj : (a.takeWhile (· < k)).length < (a.take j).length := by
        have h1 := List.length_take (i := j) (l := a)
        omega
      have hlen_btj : (a.takeWhile (· < k)).length < (b.take j).length := by
        have h1 := List.length_take (i := j) (l := b)
        omega
      -- a[nka] = b[nka] via the agreement (?-form: the lists differ under the getElem)
      have hq : (a.take j)[(a.takeWhile (· < k)).length]?
          = (b.take j)[(a.takeWhile (· < k)).length]? := by rw [hagree]
      have h1 : (a.take j)[(a.takeWhile (· < k)).length]?
          = some ((a.take j)[(a.takeWhile (· < k)).length]) :=
        List.getElem?_eq_getElem hlen_atj
      have h2 : (b.take j)[(a.takeWhile (· < k)).length]?
          = some ((b.take j)[(a.takeWhile (· < k)).length]) :=
        List.getElem?_eq_getElem hlen_btj
      rw [h1, h2] at hq
      have hab : a[(a.takeWhile (· < k)).length]
          = b[(a.takeWhile (· < k)).length] := by
        have h3 : (a.take j)[(a.takeWhile (· < k)).length]
            = a[(a.takeWhile (· < k)).length] := by rw [List.getElem_take]
        have h4 : (b.take j)[(a.takeWhile (· < k)).length]
            = b[(a.takeWhile (· < k)).length] := by rw [List.getElem_take]
        rw [← h3, ← h4]
        rw [Option.some.injEq] at hq
        exact hq
      -- b[nka] < k: inside b's block
      have hbbound : (a.takeWhile (· < k)).length
          < (b.take ((b.takeWhile (· < k)).length)).length := by
        have h1 := List.length_take (i := (b.takeWhile (· < k)).length) (l := b)
        omega
      have hbmem : b[(a.takeWhile (· < k)).length] < k := by
        have hmem : b[(a.takeWhile (· < k)).length] ∈ b.takeWhile (· < k) := by
          rw [htw_b]
          have h1 : b[(a.takeWhile (· < k)).length]
              = (b.take ((b.takeWhile (· < k)).length))[(a.takeWhile (· < k)).length] := by
            rw [List.getElem_take]
          rw [h1]
          exact List.getElem_mem hbbound
        exact decide_eq_true_iff.mp
          (List.mem_takeWhile_imp (p := fun z => decide (z < k)) hmem)
      exact absurd (by rw [hab]; exact hbmem) hstop
    · -- nka = a.length: the takes' lengths contradict hagree
      have h1 := congrArg List.length hagree
      have h2 := List.length_take (i := j) (l := a)
      have h3 := List.length_take (i := j) (l := b)
      omega

/-- **The takeWhile blocks are prefix-monotone in the cut level:** for
    `k ≤ k'`, the k-block of `p` is a prefix of the k'-block (the k'-block
    only extends further right). -/
lemma takeWhile_prefix_of_le (k k' : ℕ) (p : List ℕ) (h : k ≤ k') :
    p.takeWhile (· < k) <+: p.takeWhile (· < k') := by
  induction p with
  | nil => exact List.nil_prefix
  | cons x p ih =>
    rcases Nat.lt_or_ge x k with hx | hx
    · have hxk' : x < k' := Nat.lt_of_lt_of_le hx h
      have h1 : (x :: p).takeWhile (· < k) = x :: p.takeWhile (· < k) := by
        simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hx]
        exact if_pos trivial
      have h2 : (x :: p).takeWhile (· < k') = x :: p.takeWhile (· < k') := by
        simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hxk']
        exact if_pos trivial
      rw [h1, h2]
      obtain ⟨t, ht⟩ := ih
      exact ⟨t, congrArg (fun l => x :: l) ht⟩
    · have h1 : (x :: p).takeWhile (· < k) = [] := by
        simp only [List.takeWhile_cons, decide_eq_false_iff_not.mpr
          (Nat.not_lt.mpr hx)]
        exact if_neg Bool.false_ne_true
      rw [h1]
      exact List.nil_prefix

/-- **The cut positions are monotone in the cut level** (the length form of
    `takeWhile_prefix_of_le`). -/
lemma takeWhile_length_le_of_le (k k' : ℕ) (p : List ℕ) (h : k ≤ k') :
    (p.takeWhile (· < k)).length ≤ (p.takeWhile (· < k')).length :=
  List.IsPrefix.length_le (takeWhile_prefix_of_le k k' p h)

/-- **The k-cut is a prefix of the profile:** `kcut k p <+: p`.  The cut is
    the below-k block plus (when it exists) the first ≥ k entry —
    exactly the profile's own prefix up to that entry.  This makes every
    entry-identification `kcut k p [i] = p[i]` (for `i < |kcut k p|`)
    immediate. -/
lemma kcut_prefix_of_self (k : ℕ) (p : List ℕ) : kcut k p <+: p := by
  unfold kcut
  by_cases hd : p.dropWhile (· < k) = []
  · rw [hd, List.append_nil]
    have hall : ∀ x ∈ p, decide (x < k) = true :=
      List.dropWhile_eq_nil_iff.mp hd
    rw [List.takeWhile_eq_self_iff.mpr hall]
  · obtain ⟨h, t, hd'⟩ := List.exists_cons_of_ne_nil hd
    have hmatch : (match p.dropWhile (· < k) with
        | [] => [] | h' :: _ => [h']) = [h] := by rw [hd']
    rw [hmatch]
    have hsplit : p.takeWhile (· < k) ++ h :: t = p := by
      rw [← hd', List.takeWhile_append_dropWhile]
    refine ⟨t, ?_⟩
    rw [List.append_assoc, List.singleton_append]
    exact hsplit

/-- **The cut-structure fact (the assembly's uniform transport):** the k-cut
    of `p` is `p.take n ++ [p[n]]` where `n := (p.takeWhile (· < k)).length`
    (when `n < |p|`), and `kcut k p = p` (when `n = |p|`; all entries < k).
    The cut position n is the first ≥ k index, and the boundary value is
    `p[n]` itself — carried from `takeWhile_stop`. -/
lemma kcut_struct (k : ℕ) (p : List ℕ) :
    kcut k p = p.take ((p.takeWhile (· < k)).length)
      ++ (match p.drop ((p.takeWhile (· < k)).length) with
          | [] => [] | h :: _ => [h]) := by
  have key : ∀ q : List ℕ, q.drop ((q.takeWhile (fun x => decide (x < k))).length)
      = q.dropWhile (fun x => decide (x < k)) := by
    intro q
    induction q with
    | nil => simp [List.dropWhile]
    | cons x q ih =>
      by_cases hx : x < k
      · have htw : (x :: q).takeWhile (fun z => decide (z < k))
            = x :: q.takeWhile (fun z => decide (z < k)) := by
          simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hx]
          exact if_pos trivial
        have hlen : ((x :: q).takeWhile (fun z => decide (z < k))).length
            = (q.takeWhile (fun z => decide (z < k))).length + 1 := by
          rw [htw]; rfl
        have hdw : (x :: q).dropWhile (fun z => decide (z < k))
            = q.dropWhile (fun z => decide (z < k)) := by
          simp only [List.dropWhile_cons, decide_eq_true_iff.mpr hx]
          exact if_pos trivial
        rw [hlen, hdw]
        show q.drop ((q.takeWhile (fun z => decide (z < k))).length)
            = q.dropWhile (fun z => decide (z < k))
        exact ih
      · have htw : (x :: q).takeWhile (fun z => decide (z < k)) = [] := by
          simp only [List.takeWhile_cons, decide_eq_false_iff_not.mpr hx,
            if_neg Bool.false_ne_true]
        have hlen : ((x :: q).takeWhile (fun z => decide (z < k))).length = 0 := by
          rw [htw]; rfl
        have hdw : (x :: q).dropWhile (fun z => decide (z < k)) = x :: q := by
          simp only [List.dropWhile_cons, decide_eq_false_iff_not.mpr hx,
            if_neg Bool.false_ne_true]
        rw [hlen, hdw]
        rfl
  have hdropn := key p
  unfold kcut
  rw [hdropn]
  conv_lhs => rw [takeWhile_eq_take_self]

/-- **The append-injection helper:** if `X ++ Z = Y ++ W` and
    `|X| = |Y|`, then `X = Y` and `Z = W`.  (`take_left` splits the take
    part, `drop_append_eq` the tail.) -/
lemma append_inj_of_length_eq {X Y Z W : List ℕ}
    (hApp : X ++ Z = Y ++ W) (hlen : X.length = Y.length) :
    X = Y ∧ Z = W := by
  refine ⟨?_, ?_⟩
  · have h1 : (X ++ Z).take X.length = (Y ++ W).take X.length := by rw [hApp]
    rw [List.take_left, hlen, List.take_left] at h1
    exact h1
  · have h1 : (X ++ Z).drop X.length = (Y ++ W).drop X.length := by rw [hApp]
    rw [List.drop_append_eq, hlen, List.drop_append_eq] at h1
    exact h1

/-- **The match-term length bound:** the tail-piece of the k-cut structure
    (the `match ... with | [] => [] | h :: _ => [h]` term) has length
    ≤ 1. -/
lemma match_length_le_one (n : ℕ) (p : List ℕ) :
    (match p.drop n with
    | [] => [] | h :: _ => [h]).length ≤ 1 := by
  cases hd : p.drop n with
  | nil => simp
  | cons h t => simp

/-- **The match-term's emptiness characterization:** the tail-piece is
    empty iff `n ≥ |p|` (the drop is empty exactly then). -/
lemma match_nil_iff (n : ℕ) (p : List ℕ) :
    (match p.drop n with
    | [] => [] | h :: _ => [h]) = [] ↔ p.drop n = [] := by
  constructor
  · intro h
    by_cases hcon : p.drop n = []
    · exact hcon
    · obtain ⟨c, t, hd'⟩ := List.exists_cons_of_ne_nil hcon
      rw [hd'] at h
      simp at h
  · intro h
    rw [h]

/-- **The drop-emptiness bound:** `p.drop n = []` iff `n ≥ |p|`. -/
lemma drop_nil_iff_le (n : ℕ) (p : List ℕ) :
    p.drop n = [] ↔ n ≥ p.length := by
  constructor
  · intro h
    rcases Nat.lt_or_ge n p.length with hlt | hge
    · have h1 : (p.drop n).length = p.length - n := by rw [List.length_drop]
      have h2 : (p.drop n).length = 0 := by rw [h]; rfl
      have h3 : 0 < p.length - n := by omega
      omega
    · exact hge
  · intro h
    exact List.drop_eq_nil_of_le h

/-- **STEP 1a of the equal-cuts case (the cut positions agree):** if the
    k'-cuts of `a` and `b` are equal (as lists), the k'-cut positions agree.

    The heart: if `nka' < nkb'`, the cut-length arithmetic forces
    `|Ma| = 1, |Mb| = 0`; the common cut-entry at `nka'` decodes to
    `a[nka'] ≥ k'` (a's boundary) on `a`'s side and `b[nka'] < k'`
    (inside `b`'s below-k' block) on `b`'s side — contradiction. -/
lemma cut_pos_eq_of_cut_eq (k' : ℕ) (a b : List ℕ) :
    kcut k' a = kcut k' b →
    (a.takeWhile (· < k')).length = (b.takeWhile (· < k')).length := by
  intro heq
  set nka' := (a.takeWhile (· < k')).length with hnka'
  set nkb' := (b.takeWhile (· < k')).length with hnkb'
  -- the cut structures restated at the set-atoms
  have hsk_a : kcut k' a = a.take nka'
      ++ (match a.drop nka' with
        | [] => [] | h :: _ => [h]) := by
    rw [hnka']
    exact kcut_struct k' a
  have hsk_b : kcut k' b = b.take nkb'
      ++ (match b.drop nkb' with
        | [] => [] | h :: _ => [h]) := by
    rw [hnkb']
    exact kcut_struct k' b
  -- the length arithmetic
  have hclen : (kcut k' a).length = (kcut k' b).length :=
    congrArg List.length heq
  have hMa_len : (match a.drop nka' with
      | [] => [] | h :: _ => [h]).length ≤ 1 := match_length_le_one nka' a
  have hMb_len : (match b.drop nkb' with
      | [] => [] | h :: _ => [h]).length ≤ 1 := match_length_le_one nkb' b
  have hMa_nil : (match a.drop nka' with
      | [] => [] | h :: _ => [h]).length = 0 ↔ nka' ≥ a.length := by
    rw [List.length_eq_zero_iff, match_nil_iff, drop_nil_iff_le]
  have hMb_nil : (match b.drop nkb' with
      | [] => [] | h :: _ => [h]).length = 0 ↔ nkb' ≥ b.length := by
    rw [List.length_eq_zero_iff, match_nil_iff, drop_nil_iff_le]
  have hsplit_a : nka' + (match a.drop nka' with
      | [] => [] | h :: _ => [h]).length = (kcut k' a).length := by
    rw [hsk_a, List.length_append, List.length_take,
      Nat.min_eq_left (List.Sublist.length_le
        (List.takeWhile_sublist (fun x => decide (x < k'))))]
  have hsplit_b : nkb' + (match b.drop nkb' with
      | [] => [] | h :: _ => [h]).length = (kcut k' b).length := by
    rw [hsk_b, List.length_append, List.length_take,
      Nat.min_eq_left (List.Sublist.length_le
        (List.takeWhile_sublist (fun x => decide (x < k'))))]
  have hsum : nka' + (match a.drop nka' with
      | [] => [] | h :: _ => [h]).length
      = nkb' + (match b.drop nkb' with
      | [] => [] | h :: _ => [h]).length := by
    rw [hsplit_a, hsplit_b, hclen]
  have hle_a : nka' ≤ a.length :=
    List.Sublist.length_le (List.takeWhile_sublist (fun x => decide (x < k')))
  have hle_b : nkb' ≤ b.length :=
    List.Sublist.length_le (List.takeWhile_sublist (fun x => decide (x < k')))
  by_contra hcon
  push Not at hcon
  have hne : nka' ≠ nkb' := hcon
  rcases Nat.lt_or_ge nka' nkb' with hlt | hge
  · -- nka' < nkb'
    have hMa1 : (match a.drop nka' with
        | [] => [] | h :: _ => [h]).length = 1 := by
      rcases Nat.eq_zero_or_pos (match a.drop nka' with
        | [] => [] | h :: _ => [h]).length with h0 | hp
      · rw [h0] at hsum; omega
      · omega
    have hMb0 : (match b.drop nkb' with
        | [] => [] | h :: _ => [h]).length = 0 := by omega
    rw [hMb_nil] at hMb0
    have hnka_lt : nka' < a.length := by omega
    have hstop := takeWhile_stop k' a hnka_lt
    have hcent : (kcut k' a)[nka']? = (kcut k' b)[nka']? := by
      rw [heq]
    have hLlen : nka' < (kcut k' a).length := by omega
    have hRlen : nka' < (kcut k' b).length := by omega
    -- LHS decodes to a[nka']
    have hLdec : (kcut k' a)[nka']? = some (a[nka']) := by
      rcases hdropA : a.drop nka' with _ | ⟨c, t⟩
      · rw [hdropA] at hMa1; simp at hMa1
      · have hMa1' : (match a.drop nka' with
          | [] => [] | h :: _ => [h]) = [c] := by rw [hdropA]
        have h1 : (kcut k' a)[nka']? = (a.take nka' ++ [c])[nka']? := by
          rw [hsk_a, hMa1']
        rw [h1, List.getElem?_append, List.length_take,
          Nat.min_eq_left (List.Sublist.length_le
            (List.takeWhile_sublist (fun x => decide (x < k')))),
          if_neg (by omega : ¬ (nka' < nka'))]
        rw [Nat.sub_self, List.getElem?_cons_zero]
        -- the cons-head is c; c = a[nka'] by the drop-entry transport
        have h5 : (a.drop nka')[0]? = a[nka']? := by
          rw [List.getElem?_drop, Nat.add_zero]
        rw [hdropA, List.getElem?_cons_zero] at h5
        have h6 : c = a[nka'] := by
          rw [List.getElem?_eq_getElem hnka_lt] at h5
          rw [Option.some.injEq] at h5
          exact h5
        rw [h6]
    -- RHS decodes to b[nka']
    have hRdec : (kcut k' b)[nka']? = some (b[nka']) := by
      have h1 : (kcut k' b)[nka']? = (b.take nkb'
          ++ (match b.drop nkb' with
            | [] => [] | h :: _ => [h]))[nka']? := by rw [hsk_b]
      have htk : nka' < (b.take nkb').length := by
        rw [List.length_take]
        have h1 := hle_b
        omega
      rw [h1, List.getElem?_append, if_pos htk,
        List.getElem?_eq_getElem htk]
      congr 1
      exact List.getElem_take
    have hRlt : b[nka'] < k' := by
      have htw_b : b.take nkb' = b.takeWhile (· < k') := by
        rw [hnkb']
        exact (takeWhile_eq_take_self k' b).symm
      have htk2 : nka' < (b.take nkb').length := by
        rw [List.length_take]
        have h1 := hle_b
        omega
      have hmem : b[nka'] ∈ b.takeWhile (· < k') := by
        rw [← htw_b]
        exact (List.getElem_take (xs := b) (j := nkb') (i := nka')).symm ▸
          (List.getElem_mem htk2)
      exact decide_eq_true_iff.mp (List.mem_takeWhile_imp
        (p := fun z => decide (z < k')) hmem)
    rw [hLdec, hRdec] at hcent
    have haeq : a[nka'] = b[nka'] := by
      rw [Option.some.injEq] at hcent
      exact hcent
    exact hstop (haeq ▸ hRlt)
  · -- nka' > nkb': the symmetric argument (roles of a/b swapped)
    have hMb1 : (match b.drop nkb' with
        | [] => [] | h :: _ => [h]).length = 1 := by
      rcases Nat.eq_zero_or_pos (match b.drop nkb' with
        | [] => [] | h :: _ => [h]).length with h0 | hp
      · rw [h0] at hsum; omega
      · omega
    have hMa0 : (match a.drop nka' with
        | [] => [] | h :: _ => [h]).length = 0 := by omega
    rw [hMa_nil] at hMa0
    have hnkb_lt : nkb' < b.length := by omega
    have hstop_b := takeWhile_stop k' b hnkb_lt
    have hcent : (kcut k' a)[nkb']? = (kcut k' b)[nkb']? := by
      rw [heq]
    have hLlen : nkb' < (kcut k' a).length := by omega
    have hRlen : nkb' < (kcut k' b).length := by omega
    -- RHS decodes to b[nkb'] (the boundary)
    have hRdec : (kcut k' b)[nkb']? = some (b[nkb']) := by
      rcases hdropB : b.drop nkb' with _ | ⟨c, t⟩
      · rw [hdropB] at hMb1; simp at hMb1
      · have hMb1' : (match b.drop nkb' with
          | [] => [] | h :: _ => [h]) = [c] := by rw [hdropB]
        have h1 : (kcut k' b)[nkb']? = (b.take nkb' ++ [c])[nkb']? := by
          rw [hsk_b, hMb1']
        rw [h1, List.getElem?_append, List.length_take,
          Nat.min_eq_left (List.Sublist.length_le
            (List.takeWhile_sublist (fun x => decide (x < k')))),
          if_neg (by omega : ¬ (nkb' < nkb')),
          Nat.sub_self, List.getElem?_cons_zero]
        -- the cons-head is c; c = b[nkb'] by the drop-entry transport
        have h5 : (b.drop nkb')[0]? = b[nkb']? := by
          rw [List.getElem?_drop, Nat.add_zero]
        rw [hdropB, List.getElem?_cons_zero] at h5
        have h6 : c = b[nkb'] := by
          rw [List.getElem?_eq_getElem hnkb_lt] at h5
          rw [Option.some.injEq] at h5
          exact h5
        rw [h6]
    -- LHS decodes to a[nkb'] < k'
    have hLdec : (kcut k' a)[nkb']? = some (a[nkb']) := by
      have h1 : (kcut k' a)[nkb']? = (a.take nka'
          ++ (match a.drop nka' with
            | [] => [] | h :: _ => [h]))[nkb']? := by rw [hsk_a]
      rw [show (match a.drop nka' with
        | [] => [] | h :: _ => [h]) = [] from by
        rw [match_nil_iff, drop_nil_iff_le]
        exact hMa0, List.append_nil] at h1
      have htkA : nkb' < (a.take nka').length := by
        rw [List.length_take]
        have hlea := hle_a
        omega
      rw [h1, List.getElem?_eq_getElem htkA]
      congr 1
      exact List.getElem_take
    have hLlt : a[nkb'] < k' := by
      have htw_a : a.take nka' = a.takeWhile (· < k') := by
        rw [hnka']
        exact (takeWhile_eq_take_self k' a).symm
      have htkA2 : nkb' < (a.take nka').length := by
        rw [List.length_take]
        have hlea := hle_a
        omega
      have hmem : a[nkb'] ∈ a.takeWhile (· < k') := by
        rw [← htw_a]
        exact (List.getElem_take (xs := a) (j := nka') (i := nkb')).symm ▸
          (List.getElem_mem htkA2)
      exact decide_eq_true_iff.mp (List.mem_takeWhile_imp
        (p := fun z => decide (z < k')) hmem)
    rw [hLdec, hRdec] at hcent
    have hbeq : a[nkb'] = b[nkb'] := by
      rw [Option.some.injEq] at hcent
      exact hcent
    exact hstop_b (hbeq ▸ hLlt)

/-- **The drop-split helper:** `a.drop n = (a.take m).drop n ++ a.drop m`
    for `n ≤ m ≤ |a|` (the append-split through the intermediate take). -/
lemma drop_split_at (a : List ℕ) (n m : ℕ) (h1 : n ≤ m) (h2 : m ≤ a.length) :
    a.drop n = (a.take m).drop n ++ a.drop m := by
  have h1' : (a.take m ++ a.drop m).drop n
      = (a.take m).drop n ++ a.drop m := by
    have hlen : n - (a.take m).length = 0 := by
      rw [List.length_take]
      omega
    rw [List.drop_append, hlen, List.drop_zero]
  have hsplit : a = a.take m ++ a.drop m := (List.take_append_drop m a).symm
  conv_lhs => rw [hsplit]
  exact h1'

/-- **STEP 2 of the equal-cuts case (the k-cuts agree):** if the k'-cuts of
    `a` and `b` are equal (`k ≤ k'`), the k-cuts are equal.  With the
    cut positions agreed (STEP 1), the take-parts agree (append-injection;
    the take lengths are the cut positions themselves), and the k-structures
    unfold identically: the k-boundary values are the common take-part's
    entries at the k-positions, and the trichotomy on the k-positions is
    killed by the boundary-value contradiction. -/
lemma kcut_eq_of_le_of_eq (k k' : ℕ) (a b : List ℕ) (h : k ≤ k')
    (heq : kcut k' a = kcut k' b) :
    kcut k a = kcut k b := by
  -- the cut positions agree (STEP 1)
  have hpos := cut_pos_eq_of_cut_eq k' a b heq
  set nka := (a.takeWhile (· < k)).length with hnka
  set nkb := (b.takeWhile (· < k)).length with hnkb
  set nk'a := (a.takeWhile (· < k')).length with hnka'
  set nk'b := (b.takeWhile (· < k')).length with hnkb'
  have hpos' : nk'a = nk'b := hpos
  -- the cut structures at the set-atoms
  have hsk_a : kcut k' a = a.take nk'a
      ++ (match a.drop nk'a with
        | [] => [] | hh :: _ => [hh]) := by
    rw [hnka']; exact kcut_struct k' a
  have hsk_b : kcut k' b = b.take nk'b
      ++ (match b.drop nk'b with
        | [] => [] | hh :: _ => [hh]) := by
    rw [hnkb']; exact kcut_struct k' b
  rw [hsk_a, hsk_b] at heq
  -- the take lengths are the cut positions
  have hlenA : (a.take nk'a).length = nk'a := by
    rw [List.length_take, Nat.min_eq_left (List.Sublist.length_le
      (List.takeWhile_sublist (fun x => decide (x < k'))))]
  have hlenB : (b.take nk'b).length = nk'b := by
    rw [List.length_take, Nat.min_eq_left (List.Sublist.length_le
      (List.takeWhile_sublist (fun x => decide (x < k'))))]
  -- the append-injection gives the common take-part and the tails
  have hinj := append_inj_of_length_eq heq (by rw [hlenA, hlenB, hpos'])
  have hT : a.take nk'a = b.take nk'b := hinj.1
  have hinj2 : (match a.drop nk'a with
      | [] => [] | hh :: _ => [hh])
      = (match b.drop nk'b with
      | [] => [] | hh :: _ => [hh]) := hinj.2
  -- the k-level facts
  have hle1 : nka ≤ nk'a := takeWhile_length_le_of_le k k' a h
  have hle2 : nkb ≤ nk'b := takeWhile_length_le_of_le k k' b h
  have hle_a : nka ≤ a.length :=
    List.Sublist.length_le (List.takeWhile_sublist (fun x => decide (x < k)))
  have hle_b : nkb ≤ b.length :=
    List.Sublist.length_le (List.takeWhile_sublist (fun x => decide (x < k)))
  have hle_a' : nk'a ≤ a.length :=
    List.Sublist.length_le (List.takeWhile_sublist (fun x => decide (x < k')))
  have hle_b' : nk'b ≤ b.length :=
    List.Sublist.length_le (List.takeWhile_sublist (fun x => decide (x < k')))
  have hlenA' : (a.take nk'a).length = nk'a := hlenA
  have hlenB' : (b.take nk'b).length = nk'b := hlenB
  -- the k'-drops' emptiness agrees (else hinj2 is [] = [h] — false)
  have hemptyA : a.drop nk'a = [] ↔ b.drop nk'b = [] := by
    constructor
    · intro hE
      rw [hE] at hinj2
      by_contra hcon
      obtain ⟨c, t, hc⟩ := List.exists_cons_of_ne_nil hcon
      rw [show (match b.drop nk'b with
        | [] => [] | hh :: _ => [hh]) = [c] from by rw [hc]] at hinj2
      simp at hinj2
    · intro hE
      rw [hE] at hinj2
      by_contra hcon
      obtain ⟨c, t, hc⟩ := List.exists_cons_of_ne_nil hcon
      rw [show (match a.drop nk'a with
        | [] => [] | hh :: _ => [hh]) = [c] from by rw [hc]] at hinj2
      simp at hinj2
  -- the k-cut structures
  have hks_a : kcut k a = a.take nka
      ++ (match a.drop nka with
        | [] => [] | hh :: _ => [hh]) := by
    rw [hnka]; exact kcut_struct k a
  have hks_b : kcut k b = b.take nkb
      ++ (match b.drop nkb with
        | [] => [] | hh :: _ => [hh]) := by
    rw [hnkb]; exact kcut_struct k b
  -- the trichotomy on the k-positions
  rcases Nat.lt_trichotomy nka nkb with hlt | heqk | hgt
  · -- nka < nkb: T[nka] ≥ k (a's boundary) vs < k (inside b's block) — contra
    exfalso
    have hnka_lt : nka < a.length := by omega
    have hstop := takeWhile_stop k a hnka_lt
    -- the entry transport at the ?-level (no index-proofs), then decode
    have hcent2 : (a.take nk'a)[nka]? = (b.take nk'b)[nka]? :=
      congrArg (fun l : List ℕ => l[nka]?) hT
    rw [List.getElem?_eq_getElem (by rw [hlenA]; omega),
      List.getElem?_eq_getElem (by rw [hlenB]; omega)] at hcent2
    rw [Option.some.injEq] at hcent2
    have h1 : a[nka] = (a.take nk'a)[nka] :=
      (List.getElem_take (xs := a) (j := nk'a) (i := nka)).symm
    have h2 : b[nka] = (b.take nk'b)[nka] :=
      (List.getElem_take (xs := b) (j := nk'b) (i := nka)).symm
    have hTval : a[nka] = b[nka] := by
      calc a[nka] = (a.take nk'a)[nka] := h1
        _ = (b.take nk'b)[nka] := hcent2
        _ = b[nka] := h2.symm
    have htwb : b.take nkb = b.takeWhile (· < k) := by
      rw [hnkb]; exact (takeWhile_eq_take_self k b).symm
    have hblt : b[nka] < k := by
      have hmem : b[nka] ∈ b.take nkb := by
        rw [← List.getElem_take (xs := b) (j := nkb) (i := nka)
          (h := by rw [List.length_take]; omega)]
        exact List.getElem_mem (by
          rw [List.length_take]
          have h3 := hle_b
          omega)
      have hmem' : b[nka] ∈ b.takeWhile (· < k) := by
        rw [← htwb]
        exact hmem
      exact decide_eq_true_iff.mp (List.mem_takeWhile_imp
        (p := fun z => decide (z < k)) hmem')
    exact hstop (hTval ▸ hblt)
  · -- nka = nkb: the structures unfold identically
    have htake : a.take nka = b.take nkb := by
      have hstep1 : a.take nka = (a.take nk'a).take nka := by
        rw [List.take_take, Nat.min_eq_left hle1]
      have hstep3 : (b.take nk'b).take nka = b.take nkb := by
        rw [heqk, List.take_take, Nat.min_eq_left hle2]
      calc a.take nka = (a.take nk'a).take nka := hstep1
        _ = (b.take nk'b).take nka :=
          congrArg (fun l : List ℕ => l.take nka) hT
        _ = b.take nkb := hstep3
    have hdropA : a.drop nka
        = (a.take nk'a).drop nka ++ a.drop nk'a :=
      drop_split_at a nka nk'a (by omega) (by omega)
    have hdropB : b.drop nkb
        = (b.take nk'b).drop nkb ++ b.drop nk'b :=
      drop_split_at b nkb nk'b (by omega) (by omega)
    -- the heads of the k-drops agree (as ?-entries)
    have hheads : (a.drop nka)[0]? = (b.drop nkb)[0]? := by
      by_cases hTlt : nka < nk'a
      · -- nka < |T|: both heads are T's entry at nka
        have htk : nka < (a.take nk'a).length := by
          rw [hlenA']; omega
        have htk' : nka < (b.take nk'b).length := by
          rw [hlenB']; omega
        have hstep1 : (a.drop nka)[0]?
            = ((a.take nk'a).drop nka ++ a.drop nk'a)[0]? := by rw [hdropA]
        have hstep3 : ((b.take nk'b).drop nkb ++ b.drop nk'b)[0]?
            = (b.drop nkb)[0]? := by rw [hdropB]
        -- the T-tail heads agree (the common take-part's tails)
        have hTdrop : (a.take nk'a).drop nka = (b.take nk'b).drop nkb := by
          calc (a.take nk'a).drop nka = (b.take nk'b).drop nka :=
              congrArg (fun l : List ℕ => l.drop nka) hT
            _ = (b.take nk'b).drop nkb := by rw [heqk]
        -- the T-tails are nonempty (nka < |T|)
        have hTne : 0 < ((a.take nk'a).drop nka).length := by
          have hL : (a.take nk'a).length = nk'a := by
            rw [List.length_take]; exact Nat.min_eq_left hle_a'
          have hD : (a.take nk'a).drop nka ≠ [] := by
            intro hE
            have h1 : nka ≥ (a.take nk'a).length := by
              have h9 : ((a.take nk'a).drop nka).length
                  = (a.take nk'a).length - nka := by
                rw [List.length_drop]
              rw [hE] at h9
              simp at h9
              omega
            omega
          have h2 : ((a.take nk'a).drop nka).length ≠ 0 := by
            intro h0
            rw [List.length_eq_zero_iff] at h0
            exact hD h0
          omega
        have hTne' : 0 < ((b.take nk'b).drop nkb).length := by
          rw [← hTdrop]
          exact hTne
        have hheadA : ((a.take nk'a).drop nka ++ a.drop nk'a)[0]?
            = ((a.take nk'a).drop nka)[0]? := by
          rw [List.getElem?_append, if_pos hTne]
        have hheadB : ((b.take nk'b).drop nkb ++ b.drop nk'b)[0]?
            = ((b.take nk'b).drop nkb)[0]? := by
          rw [List.getElem?_append, if_pos hTne']
        have hstep2 : ((a.take nk'a).drop nka ++ a.drop nk'a)[0]?
            = ((b.take nk'b).drop nkb ++ b.drop nk'b)[0]? := by
          rw [hheadA, hheadB, hTdrop]
        calc (a.drop nka)[0]?
            = ((a.take nk'a).drop nka ++ a.drop nk'a)[0]? := hstep1
          _ = ((b.take nk'b).drop nkb ++ b.drop nk'b)[0]? := hstep2
          _ = (b.drop nkb)[0]? := hstep3
      · -- nka = nk'a: the T-tails are empty — the heads are the k'-drops'
        -- heads — agreeing by hinj2
        have hTdropA : (a.take nk'a).drop nka = [] := by
          have hL : nka ≥ (a.take nk'a).length := by
            rw [List.length_take, Nat.min_eq_left hle_a']
            omega
          exact List.drop_eq_nil_of_le hL
        have hTdropB : (b.take nk'b).drop nkb = [] := by
          have hL : nkb ≥ (b.take nk'b).length := by
            rw [List.length_take, Nat.min_eq_left hle_b']
            omega
          exact List.drop_eq_nil_of_le hL
        have hstep1 : (a.drop nka)[0]?
            = ((a.take nk'a).drop nka ++ a.drop nk'a)[0]? := by rw [hdropA]
        have hstep3 : ((b.take nk'b).drop nkb ++ b.drop nk'b)[0]?
            = (b.drop nkb)[0]? := by rw [hdropB]
        rw [hstep1]
        rw [← hstep3]
        rw [hTdropA, hTdropB, List.nil_append, List.nil_append]
        by_cases hEA : a.drop nk'a = []
        · rw [hEA]
          rw [show b.drop nk'b = [] from hemptyA.mp hEA]
        · obtain ⟨c, t, hcA⟩ := List.exists_cons_of_ne_nil hEA
          obtain ⟨d, s, hcB⟩ := List.exists_cons_of_ne_nil
            (fun hE => hEA (by rw [hemptyA]; exact hE))
          rw [hcA, hcB, List.getElem?_cons_zero, List.getElem?_cons_zero]
          -- the heads c and d agree (hinj2's singleton-heads)
          have hcd : c = d := by
            have hcA' : (match a.drop nk'a with
              | [] => [] | hh :: _ => [hh]) = [c] := by rw [hcA]
            have hcB' : (match b.drop nk'b with
              | [] => [] | hh :: _ => [hh]) = [d] := by rw [hcB]
            rw [hcA', hcB'] at hinj2
            simp at hinj2
            exact hinj2
          rw [hcd]
    -- the match-terms agree (the heads agree and the emptiness agrees)
    have hmatchA : a.drop nka = [] ↔ b.drop nkb = [] := by
      constructor
      · intro hE
        rw [hE] at hheads
        simp only [List.getElem?_nil] at hheads
        by_contra hcon
        obtain ⟨c, t, hc⟩ := List.exists_cons_of_ne_nil hcon
        rw [hc, List.getElem?_cons_zero] at hheads
        simp at hheads
      · intro hE
        rw [hE] at hheads
        simp only [List.getElem?_nil] at hheads
        by_contra hcon
        obtain ⟨c, t, hc⟩ := List.exists_cons_of_ne_nil hcon
        rw [hc, List.getElem?_cons_zero] at hheads
        simp at hheads
    have hmatch' : (match a.drop nkb with
        | [] => [] | hh :: _ => [hh])
        = (match b.drop nkb with
        | [] => [] | hh :: _ => [hh]) := by
      by_cases hEA : a.drop nkb = []
      · have hEA' : a.drop nka = [] := by
          have h9 : a.drop nkb = [] := hEA
          rw [← congrArg (fun n => a.drop n) heqk] at h9
          exact h9
        rw [hEA, hmatchA.mp hEA']
      · obtain ⟨c, t, hcA⟩ := List.exists_cons_of_ne_nil hEA
        have hEB : b.drop nkb ≠ [] := by
          intro hE
          rw [← congrArg (fun n => a.drop n) heqk] at hEA
          exact hEA (hmatchA.mpr hE)
        obtain ⟨d, s, hcB⟩ := List.exists_cons_of_ne_nil hEB
        have hcent4 : (a.drop nkb)[0]? = (b.drop nkb)[0]? := by
          rw [← congrArg (fun n => a.drop n) heqk]
          exact hheads
        rw [hcA, hcB, List.getElem?_cons_zero, List.getElem?_cons_zero] at hcent4
        rw [Option.some.injEq] at hcent4
        rw [hcA, hcB]
        rw [hcent4]
    rw [hks_a, hks_b, htake, heqk, hmatch']
  · -- nka > nkb: symmetric
    exfalso
    have hnkb_lt : nkb < b.length := by omega
    have hstop := takeWhile_stop k b hnkb_lt
    -- the entry transport at the ?-level (no index-proofs), then decode
    have hcent2 : (b.take nk'b)[nkb]? = (a.take nk'a)[nkb]? :=
      congrArg (fun l : List ℕ => l[nkb]?) hT.symm
    rw [List.getElem?_eq_getElem (by rw [hlenB]; omega),
      List.getElem?_eq_getElem (by rw [hlenA]; omega)] at hcent2
    rw [Option.some.injEq] at hcent2
    have h1 : b[nkb] = (b.take nk'b)[nkb] :=
      (List.getElem_take (xs := b) (j := nk'b) (i := nkb)).symm
    have h2 : a[nkb] = (a.take nk'a)[nkb] :=
      (List.getElem_take (xs := a) (j := nk'a) (i := nkb)).symm
    have hTval : b[nkb] = a[nkb] := by
      calc b[nkb] = (b.take nk'b)[nkb] := h1
        _ = (a.take nk'a)[nkb] := hcent2
        _ = a[nkb] := h2.symm
    have htwa : a.take nka = a.takeWhile (· < k) := by
      rw [hnka]; exact (takeWhile_eq_take_self k a).symm
    have hblt : a[nkb] < k := by
      have hmem : a[nkb] ∈ a.take nka := by
        rw [← List.getElem_take (xs := a) (j := nka) (i := nkb)
          (h := by rw [List.length_take]; omega)]
        exact List.getElem_mem (by
          rw [List.length_take]
          have h3 := hle_a
          omega)
      have hmem' : a[nkb] ∈ a.takeWhile (· < k) := by
        rw [← htwa]
        exact hmem
      exact decide_eq_true_iff.mp (List.mem_takeWhile_imp
        (p := fun z => decide (z < k)) hmem')
    exact hstop (hTval ▸ hblt)


/-- **The prefix-take transport:** if `p` is a prefix of `a`, the first `j`
    entries of `a` (for `j ≤ |p|`) are exactly `p.take j`. -/
lemma takeOfPrefix (p a : List ℕ) (j : ℕ) (h : p <+: a) (hj : j ≤ p.length) :
    a.take j = p.take j := by
  obtain ⟨s, hs⟩ := h
  rw [← hs, List.take_append]
  have h1 : j - p.length = 0 := by omega
  rw [h1, List.take_zero, List.append_nil]

/-- **The drop-cons structure:** for `i < |a|`, the drop at `i` starts with
    the `i`-th entry and continues with the drop at `i+1`. -/
lemma drop_cons_getElem (a : List ℕ) (i : ℕ) (h : i < a.length) :
    a.drop i = a[i] :: a.drop (i+1) := by
  have hne : (a.drop i).length ≠ 0 := by
    have h1 : (a.drop i).length = a.length - i := by rw [List.length_drop]
    omega
  have hne' : a.drop i ≠ [] := by
    intro hE
    have h2 : (a.drop i).length = 0 := by rw [hE]; rfl
    rw [h2] at hne
    omega
  obtain ⟨x, s, hc⟩ := List.exists_cons_of_ne_nil hne'
  rw [hc]
  have hq1 : (a.drop i)[0]? = some x := by rw [hc, List.getElem?_cons_zero]
  have hq2 : (a.drop i)[0]? = some a[i] := by
    rw [List.getElem?_drop]
    rw [congrArg (fun n : ℕ => a[n]?) (show i + 0 = i by omega)]
    rw [List.getElem?_eq_getElem h]
  rw [hq2] at hq1
  rw [Option.some.injEq] at hq1
  rw [← hq1]
  have h3 : a.drop (i+1) = s := by
    have h4 : a.drop (i+1) = (a.drop i).drop 1 := by
      rw [List.drop_drop, Nat.add_comm]
    rw [h4, hc]
    simp
  rw [h3]

/-- **The k-cut monotonicity at a divergence point:** if `a` and `b` agree on
    their first `j` entries and `a[j] < b[j]` (with the cons-structures at
    `j`, sharing the agreement prefix), the k-cuts are profileLE-comparable
    (the shared-prefix cons-structure feeds
    `kcut_mono_of_common_prefix_lt` directly). -/
lemma kcut_mono_at_divergence (k : ℕ) (a b : List ℕ) (j : ℕ)
    (hjA : j < a.length) (hjB : j < b.length)
    (hstructA : a = a.take j ++ a[j] :: a.drop (j+1))
    (hstructB : b = a.take j ++ b[j] :: b.drop (j+1)) (hlt : a[j] < b[j]) :
    kcut k a = kcut k b ∨ profileLT (kcut k a) (kcut k b) := by
  have hres := kcut_mono_of_common_prefix_lt k (a.take j) a[j] b[j]
    (a.drop (j+1)) (b.drop (j+1)) hlt
  rw [← hstructA] at hres
  rw [← hstructB] at hres
  exact hres

/-- **STEP 3a of the level-passing lemma (the strict-lex half):** if the
    k'-cuts of `a` and `b` diverge lex-strictly at a point inside their
    common length (`(kcut k' a).take m < (kcut k' b).take m` at
    `m = min |kcut k' a| |kcut k' b|`), then the k-cuts are
    profileLE-comparable.  The divergence point `j` gives the agreement
    prefix `a.take j = b.take j` (both cuts are prefixes of the profiles)
    and the diverging entries `a[j] < b[j]` (the cut-entries are the
    profile-entries at `j`), and `kcut_mono_at_divergence` finishes. -/
lemma profileLEk_of_lex (k k' : ℕ) (a b : List ℕ) (h : k ≤ k')
    (hlex : (kcut k' a).take (min (kcut k' a).length (kcut k' b).length)
        < (kcut k' b).take (min (kcut k' a).length (kcut k' b).length)) :
    profileLEk k a b := by
  obtain ⟨j, x, y, hj, htakes, hlt, hdropA, hdropB⟩ :=
    list_lt_diverge hlex (by
      have h1 : ((kcut k' a).take (min (kcut k' a).length
          (kcut k' b).length)).length
          = min (kcut k' a).length (kcut k' b).length := by
        rw [List.length_take]; omega
      rw [h1]
      have h2 : ((kcut k' b).take (min (kcut k' a).length
          (kcut k' b).length)).length
          = min (kcut k' a).length (kcut k' b).length := by
        rw [List.length_take]; omega
      rw [h2])
  -- the min-atoms and the j-bounds
  have hminA : min (kcut k' a).length (kcut k' b).length
      ≤ (kcut k' a).length := Nat.min_le_left _ _
  have hminB : min (kcut k' a).length (kcut k' b).length
      ≤ (kcut k' b).length := Nat.min_le_right _ _
  have hlenA : ((kcut k' a).take (min (kcut k' a).length
      (kcut k' b).length)).length = min (kcut k' a).length (kcut k' b).length := by
    rw [List.length_take]; omega
  have hjm : j < min (kcut k' a).length (kcut k' b).length := by omega
  -- the take/drop simplifications
  have hTA : ((kcut k' a).take (min (kcut k' a).length (kcut k' b).length)).take j
      = (kcut k' a).take j := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hTB : ((kcut k' b).take (min (kcut k' a).length (kcut k' b).length)).take j
      = (kcut k' b).take j := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hDA : (kcut k' a).drop j
      = ((kcut k' a).take (min (kcut k' a).length (kcut k' b).length)).drop j
        ++ (kcut k' a).drop (min (kcut k' a).length (kcut k' b).length) :=
    drop_split_at (kcut k' a) j (min (kcut k' a).length (kcut k' b).length)
      (by omega) hminA
  have hDB : (kcut k' b).drop j
      = ((kcut k' b).take (min (kcut k' a).length (kcut k' b).length)).drop j
        ++ (kcut k' b).drop (min (kcut k' a).length (kcut k' b).length) :=
    drop_split_at (kcut k' b) j (min (kcut k' a).length (kcut k' b).length)
      (by omega) hminB
  have hDA' : (kcut k' a).drop (j+1)
      = ((kcut k' a).take (min (kcut k' a).length (kcut k' b).length)).drop (j+1)
        ++ (kcut k' a).drop (min (kcut k' a).length (kcut k' b).length) :=
    drop_split_at (kcut k' a) (j+1) (min (kcut k' a).length (kcut k' b).length)
      (by omega) hminA
  have hDB' : (kcut k' b).drop (j+1)
      = ((kcut k' b).take (min (kcut k' a).length (kcut k' b).length)).drop (j+1)
        ++ (kcut k' b).drop (min (kcut k' a).length (kcut k' b).length) :=
    drop_split_at (kcut k' b) (j+1) (min (kcut k' a).length (kcut k' b).length)
      (by omega) hminB
  -- the agreement at j (both cuts are prefixes of the profiles)
  have hagree : a.take j = b.take j := by
    have h1 : a.take j = (kcut k' a).take j := takeOfPrefix _ _ _
      (kcut_prefix_of_self k' a) (by omega)
    have h2 : b.take j = (kcut k' b).take j := takeOfPrefix _ _ _
      (kcut_prefix_of_self k' b) (by omega)
    calc a.take j = (kcut k' a).take j := h1
      _ = ((kcut k' a).take (min (kcut k' a).length
            (kcut k' b).length)).take j := by rw [hTA]
      _ = ((kcut k' b).take (min (kcut k' a).length
            (kcut k' b).length)).take j := htakes
      _ = (kcut k' b).take j := by rw [hTB]
      _ = b.take j := by rw [h2]
  -- the entries: x = ((kcut k' a).drop j)[0], y = ((kcut k' b).drop j)[0]
  have hposA : 0 < (((kcut k' a).take (min (kcut k' a).length
      (kcut k' b).length)).drop j).length := by
    have h1 : (((kcut k' a).take (min (kcut k' a).length
        (kcut k' b).length)).drop j).length
        = ((kcut k' a).take (min (kcut k' a).length
        (kcut k' b).length)).length - j := by rw [List.length_drop]
    rw [hlenA] at h1
    omega
  have hposB : 0 < (((kcut k' b).take (min (kcut k' a).length
      (kcut k' b).length)).drop j).length := by
    have h1 : (((kcut k' b).take (min (kcut k' a).length
        (kcut k' b).length)).drop j).length
        = ((kcut k' b).take (min (kcut k' a).length
        (kcut k' b).length)).length - j := by rw [List.length_drop]
    have hlenB : ((kcut k' b).take (min (kcut k' a).length
        (kcut k' b).length)).length = min (kcut k' a).length
        (kcut k' b).length := by rw [List.length_take]; omega
    rw [hlenB] at h1
    omega
  have hdropjA : 0 < ((kcut k' a).drop j).length := by
    have h1 : ((kcut k' a).drop j).length
        = (((kcut k' a).take (min (kcut k' a).length
          (kcut k' b).length)).drop j).length
          + ((kcut k' a).drop (min (kcut k' a).length
          (kcut k' b).length)).length := by
      rw [hDA, List.length_append]
    omega
  have hdropjB : 0 < ((kcut k' b).drop j).length := by
    have h1 : ((kcut k' b).drop j).length
        = (((kcut k' b).take (min (kcut k' a).length
          (kcut k' b).length)).drop j).length
          + ((kcut k' b).drop (min (kcut k' a).length
          (kcut k' b).length)).length := by
      rw [hDB, List.length_append]
    omega
  have hxA : x = ((kcut k' a).drop j)[0] := by
    have hq : some x = ((kcut k' a).drop j)[0]? := by
      have hx1 : some x = (((kcut k' a).take (min (kcut k' a).length
          (kcut k' b).length)).drop j)[0]? := by
        rw [hdropA, List.getElem?_cons_zero]
      have hx2 : ((kcut k' a).drop j)[0]?
          = (((kcut k' a).take (min (kcut k' a).length
          (kcut k' b).length)).drop j)[0]? := by
        rw [hDA, List.getElem?_append, if_pos hposA]
      rw [← hx2] at hx1
      exact hx1
    rw [List.getElem?_eq_getElem hdropjA] at hq
    rw [Option.some.injEq] at hq
    exact hq
  have hyB : y = ((kcut k' b).drop j)[0] := by
    have hq : some y = ((kcut k' b).drop j)[0]? := by
      have hy1 : some y = (((kcut k' b).take (min (kcut k' a).length
          (kcut k' b).length)).drop j)[0]? := by
        rw [hdropB, List.getElem?_cons_zero]
      have hy2 : ((kcut k' b).drop j)[0]?
          = (((kcut k' b).take (min (kcut k' a).length
          (kcut k' b).length)).drop j)[0]? := by
        rw [hDB, List.getElem?_append, if_pos hposB]
      rw [← hy2] at hy1
      exact hy1
    rw [List.getElem?_eq_getElem hdropjB] at hq
    rw [Option.some.injEq] at hq
    exact hq
  -- the cut lengths are bounded by the profile lengths
  have hcutlenA : (kcut k' a).length ≤ a.length := by
    obtain ⟨t, ht⟩ := kcut_prefix_of_self k' a
    have h1 := congrArg List.length ht
    rw [List.length_append] at h1
    omega
  have hcutlenB : (kcut k' b).length ≤ b.length := by
    obtain ⟨t, ht⟩ := kcut_prefix_of_self k' b
    have h1 := congrArg List.length ht
    rw [List.length_append] at h1
    omega
  -- the prefix-entries: (kcut k' a)[j] = a[j], (kcut k' b)[j] = b[j]
  -- the drop-head identifications: the cut's drop at j starts with the
  -- cut's entry at j
  have hdropheadA : ((kcut k' a).drop j)[0] = (kcut k' a)[j] :=
    @List.getElem_drop ℕ (kcut k' a) j 0 hdropjA
  have hdropheadB : ((kcut k' b).drop j)[0] = (kcut k' b)[j] :=
    @List.getElem_drop ℕ (kcut k' b) j 0 hdropjB
  -- the drop-transport through the cut-prefix: a.drop n decomposes through
  -- the cut (the cut is a's prefix of length |cut|)
  have hcutA : a.take (kcut k' a).length = kcut k' a := by
    rw [takeOfPrefix (kcut k' a) a (kcut k' a).length
      (kcut_prefix_of_self k' a) (by omega), List.take_length]
  have hcutB : b.take (kcut k' b).length = kcut k' b := by
    rw [takeOfPrefix (kcut k' b) b (kcut k' b).length
      (kcut_prefix_of_self k' b) (by omega), List.take_length]
  have hadjA : a.drop j = (kcut k' a).drop j ++ a.drop (kcut k' a).length := by
    have h1 := drop_split_at a j (kcut k' a).length (by omega) hcutlenA
    rw [hcutA] at h1
    exact h1
  have hadjA' : a.drop (j+1)
      = (kcut k' a).drop (j+1) ++ a.drop (kcut k' a).length := by
    have h1 := drop_split_at a (j+1) (kcut k' a).length (by omega) hcutlenA
    rw [hcutA] at h1
    exact h1
  have hadjB : b.drop j = (kcut k' b).drop j ++ b.drop (kcut k' b).length := by
    have h1 := drop_split_at b j (kcut k' b).length (by omega) hcutlenB
    rw [hcutB] at h1
    exact h1
  have hadjB' : b.drop (j+1)
      = (kcut k' b).drop (j+1) ++ b.drop (kcut k' b).length := by
    have h1 := drop_split_at b (j+1) (kcut k' b).length (by omega) hcutlenB
    rw [hcutB] at h1
    exact h1
  -- the prefix-entries: (kcut k' a)[j] = a[j], (kcut k' b)[j] = b[j]
  -- (the heads of the drops agree: a.drop j continues the cut's drop)
  have hheadA' : 0 < (a.drop j).length := by
    have h1 : (a.drop j).length = a.length - j := by rw [List.length_drop]
    omega
  have hheadB' : 0 < (b.drop j).length := by
    have h1 : (b.drop j).length = b.length - j := by rw [List.length_drop]
    omega
  have hpentA : (kcut k' a)[j] = a[j] := by
    have h3 : (a.drop j)[0]? = ((kcut k' a).drop j)[0]? := by
      rw [hadjA, List.getElem?_append, if_pos hdropjA]
    rw [List.getElem?_eq_getElem hheadA', List.getElem?_eq_getElem hdropjA] at h3
    rw [Option.some.injEq] at h3
    have h4 : (a.drop j)[0] = a[j] := @List.getElem_drop ℕ a j 0 hheadA'
    exact hdropheadA.symm.trans (h3.symm.trans h4)
  have hpentB : (kcut k' b)[j] = b[j] := by
    have h3 : (b.drop j)[0]? = ((kcut k' b).drop j)[0]? := by
      rw [hadjB, List.getElem?_append, if_pos hdropjB]
    rw [List.getElem?_eq_getElem hheadB', List.getElem?_eq_getElem hdropjB] at h3
    rw [Option.some.injEq] at h3
    have h4 : (b.drop j)[0] = b[j] := @List.getElem_drop ℕ b j 0 hheadB'
    exact hdropheadB.symm.trans (h3.symm.trans h4)
  -- the divergence: a[j] < b[j]
  have hltAB : a[j] < b[j] := by
    rw [← hpentA, ← hpentB]
    calc (kcut k' a)[j] = ((kcut k' a).drop j)[0] := hdropheadA.symm
      _ = x := hxA.symm
      _ < y := hlt
      _ = ((kcut k' b).drop j)[0] := hyB
      _ = (kcut k' b)[j] := hdropheadB
  -- the cons-structures at j
  have hstructA : a = a.take j ++ a[j] :: a.drop (j+1) := by
    have h1 : a.drop j = x :: a.drop (j+1) := by
      rw [hadjA, hDA, hdropA, List.cons_append, List.cons_append,
        ← hDA', hadjA']
    have h2 : a.take j ++ a.drop j = a := List.take_append_drop j a
    calc a = a.take j ++ a.drop j := h2.symm
      _ = a.take j ++ (x :: a.drop (j+1)) := by rw [h1]
      _ = a.take j ++ a[j] :: a.drop (j+1) := by rw [hxA, hdropheadA, hpentA]
  have hstructB : b = a.take j ++ b[j] :: b.drop (j+1) := by
    have h1 : b.drop j = y :: b.drop (j+1) := by
      rw [hadjB, hDB, hdropB, List.cons_append, List.cons_append,
        ← hDB', hadjB']
    have h2 : b.take j ++ b.drop j = b := List.take_append_drop j b
    calc b = b.take j ++ b.drop j := h2.symm
      _ = b.take j ++ (y :: b.drop (j+1)) := by rw [h1]
      _ = b.take j ++ b[j] :: b.drop (j+1) := by rw [hyB, hdropheadB, hpentB]
      _ = a.take j ++ b[j] :: b.drop (j+1) := by rw [hagree]
  exact Or.symm (kcut_mono_at_divergence k a b j (by omega) (by omega)
    hstructA hstructB hltAB)


/-- **STEP 3b of the level-passing lemma (the tie half):** if the k'-cuts of
    `a` and `b` have equal takes at the common length with `a`'s cut strictly
    longer (the tie broken by length, longer-is-better), the k-cuts are
    profileLE-comparable.  Both k-cuts are prefixes of `a'` (the longer
    k'-cut), hence comparable; the bad ordering (`|A| < |B|`) is excluded:
    either the k-boundary of `a` sits inside the agreement (then `b`'s
    boundary is at most `a`'s, capping `|B|`), or all of `a`'s entries are
    `< k` (then `a' = a` and `|a'| = |A|` caps `|B| < |A|`). -/
lemma profileLEk_of_tie (k k' : ℕ) (a b : List ℕ) (h : k ≤ k')
    (htie : (kcut k' a).take (min (kcut k' a).length (kcut k' b).length)
        = (kcut k' b).take (min (kcut k' a).length (kcut k' b).length))
    (hlen : (kcut k' b).length < (kcut k' a).length) :
    profileLEk k a b := by
  set a' := kcut k' a with ha'
  set b' := kcut k' b with hb'
  set m := min a'.length b'.length with hmdef
  -- m = |b'| and b' is a'.take |b'|
  have hmB : m = b'.length := by
    rw [hmdef, Nat.min_eq_right hlen.le]
  have hbpref : b' = a'.take b'.length := by
    rw [hmB] at htie
    rw [htie, List.take_length]
  -- |B| ≤ |b'| (B is a prefix of b')
  have hBB : (kcut k b).length ≤ b'.length := by
    obtain ⟨t, ht⟩ := kcut_prefix_of_le k k' b h
    have h1 := congrArg List.length ht
    rw [List.length_append] at h1
    rw [hb']
    omega
  -- the k-cuts are prefixes of a' / b', realized as takes
  have hcutAB : (kcut k a).length ≤ a'.length := by
    obtain ⟨t, ht⟩ := kcut_prefix_of_le k k' a h
    have h1 := congrArg List.length ht
    rw [List.length_append] at h1
    rw [ha']
    omega
  have hselfA : a'.take (kcut k a).length = kcut k a := by
    rw [takeOfPrefix (kcut k a) a' (kcut k a).length
      (kcut_prefix_of_le k k' a h) (by omega), List.take_length]
  have hselfB : b'.take (kcut k b).length = kcut k b := by
    rw [takeOfPrefix (kcut k b) b' (kcut k b).length
      (kcut_prefix_of_le k k' b h) (by omega), List.take_length]
  have hb'len : b'.length ≤ b.length := by
    obtain ⟨t, ht⟩ := kcut_prefix_of_self k' b
    have h1 := congrArg List.length ht
    rw [List.length_append] at h1
    rw [hb']
    omega
  have hBApref_of_le : (kcut k b).length ≤ (kcut k a).length →
      kcut k b = (kcut k a).take (kcut k b).length := by
    intro hBA
    calc kcut k b = b'.take (kcut k b).length := hselfB.symm
      _ = (a'.take b'.length).take (kcut k b).length := by rw [← hbpref]
      _ = a'.take (min (kcut k b).length b'.length) := by rw [List.take_take]
      _ = a'.take (kcut k b).length := by rw [Nat.min_eq_left hBB]
      _ = (a'.take (kcut k a).length).take (kcut k b).length := by
          rw [List.take_take, Nat.min_eq_left hBA]
      _ = (kcut k a).take (kcut k b).length := by rw [hselfA]
  rcases Nat.lt_trichotomy (kcut k a).length (kcut k b).length with hAB | hEq | hBA
  · -- |A| < |B|: excluded
    exfalso
    -- the agreement: a.take |A| = b.take |A|
    have hselfA' : a.take (kcut k a).length = kcut k a := by
      rw [takeOfPrefix (kcut k a) a (kcut k a).length
        (kcut_prefix_of_self k a) (by omega), List.take_length]
    have hselfB' : b.take (kcut k b).length = kcut k b := by
      rw [takeOfPrefix (kcut k b) b (kcut k b).length
        (kcut_prefix_of_self k b) (by omega), List.take_length]
    have hAtB : kcut k a = (kcut k b).take (kcut k a).length := by
      have h1 : a'.take (kcut k a).length = b'.take (kcut k a).length := by
        calc a'.take (kcut k a).length
            = (a'.take b'.length).take (kcut k a).length := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
          _ = b'.take (kcut k a).length := by rw [← hbpref]
      have h2 : (kcut k b).take (kcut k a).length
          = b'.take (kcut k a).length := by
        rw [← hselfB, List.take_take, Nat.min_eq_left (Nat.le_of_lt hAB)]
      rw [h2, ← h1, hselfA]
    have hagree : a.take (kcut k a).length = b.take (kcut k a).length := by
      rw [hselfA']
      have h2 : b.take (kcut k a).length
          = (b.take (kcut k b).length).take (kcut k a).length := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hAB)]
      rw [h2, hselfB']
      exact hAtB
    -- the k-atoms and the cut-structures
    set nka := (a.takeWhile (· < k)).length with hnka
    set nkb := (b.takeWhile (· < k)).length with hnkb
    have hks_a : kcut k a = a.take nka
        ++ (match a.drop nka with
          | [] => [] | hh :: _ => [hh]) := by
      rw [hnka]; exact kcut_struct k a
    have hks_b : kcut k b = b.take nkb
        ++ (match b.drop nkb with
          | [] => [] | hh :: _ => [hh]) := by
      rw [hnkb]; exact kcut_struct k b
    have hlenA : (a.take nka).length = nka := by
      rw [List.length_take, Nat.min_eq_left (List.Sublist.length_le
        (List.takeWhile_sublist (fun x => decide (x < k))))]
    have hlenB : (b.take nkb).length = nkb := by
      rw [List.length_take, Nat.min_eq_left (List.Sublist.length_le
        (List.takeWhile_sublist (fun x => decide (x < k))))]
    have hmatchA : (match a.drop nka with
        | [] => [] | hh :: _ => [hh]).length ≤ 1 :=
      match_length_le_one nka a
    have hmatchB : (match b.drop nkb with
        | [] => [] | hh :: _ => [hh]).length ≤ 1 :=
      match_length_le_one nkb b
    have hlenA' : (kcut k a).length = nka
        + (match a.drop nka with | [] => [] | hh :: _ => [hh]).length := by
      rw [hks_a, List.length_append, hlenA]
    have hlenB' : (kcut k b).length = nkb
        + (match b.drop nkb with | [] => [] | hh :: _ => [hh]).length := by
      rw [hks_b, List.length_append, hlenB]
    by_cases hcase1 : nka < (kcut k a).length
    · -- a's boundary entry sits inside the agreement: b's boundary is
      -- at most nka, capping |B| ≤ nka + 1 = |A|
      have hnka_lt : nka < a.length := by
        have h1 : (kcut k a).length ≤ a.length := by
          obtain ⟨t, ht⟩ := kcut_prefix_of_self k a
          have h2 := congrArg List.length ht
          rw [List.length_append] at h2
          omega
        rw [hlenA'] at hcase1
        omega
      have hstop := takeWhile_stop k a hnka_lt
      -- the agreement at nka: a[nka] = b[nka]
      have htakeA' : a.take (nka + 1) = b.take (nka + 1) := by
        have h1 : a.take (nka + 1)
            = (a.take (kcut k a).length).take (nka + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have h2 : (b.take (kcut k a).length).take (nka + 1)
            = b.take (nka + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h1, hagree, h2]
      have hbA : nka < (a.take (nka+1)).length := by
        rw [List.length_take]; omega
      have hbB : nka < (b.take (nka+1)).length := by
        rw [List.length_take]; omega
      have hbka : a[nka] = b[nka] := by
        have hq1 : a[nka]? = (a.take (nka+1))[nka]? := by
          rw [List.getElem?_take, if_pos (by omega)]
        have hq2 : (a.take (nka+1))[nka]? = (b.take (nka+1))[nka]? :=
          congrArg (fun l : List ℕ => l[nka]?) htakeA'
        have hq3 : (b.take (nka+1))[nka]? = b[nka]? := by
          rw [List.getElem?_take, if_pos (by omega)]
        have h2 : a[nka]? = b[nka]? := by
          calc a[nka]? = (a.take (nka+1))[nka]? := hq1
            _ = (b.take (nka+1))[nka]? := hq2
            _ = b[nka]? := hq3
        have hba : nka < a.length := hnka_lt
        have hbb : nka < b.length := by omega
        rw [List.getElem?_eq_getElem hba, List.getElem?_eq_getElem hbb] at h2
        rw [Option.some.injEq] at h2
        exact h2
      -- b[nka] ≥ k ⟹ nkb ≤ nka
      have hnkb_le : nkb ≤ nka := by
        by_contra hcon
        push Not at hcon
        have ht1 : b[nka] = (b.take nkb)[nka]'(by
            rw [List.length_take]; omega) :=
          (@List.getElem_take ℕ b nkb nka
            (by rw [List.length_take]; omega)).symm
        have hmem : b[nka] ∈ b.take nkb := by
          rw [ht1]
          exact List.getElem_mem (by rw [List.length_take]; omega)
        have hmem' : b[nka] ∈ b.takeWhile (· < k) := by
          rw [takeWhile_eq_take_self k b]
          exact hmem
        have hblt : b[nka] < k := decide_eq_true_iff.mp
          (List.mem_takeWhile_imp (p := fun z => decide (z < k)) hmem')
        exact hstop (by rw [hbka]; exact hblt)
      -- |B| ≤ nkb + 1 ≤ nka + 1 = |A|, contradicting |A| < |B|
      have h1 : (kcut k a).length = nka + 1 := by
        rw [hlenA']
        omega
      have h2 : (kcut k b).length ≤ nkb + 1 := by
        rw [hlenB']
        omega
      omega
    · -- nka ≥ |A|: the match-part is empty, so a.drop nka = [], nka = |a|,
      -- all entries < k, a' = a, and |a'| = |A| caps |B| < |A|
      have hmatch0 : (match a.drop nka with
          | [] => [] | hh :: _ => [hh]).length = 0 := by
        rw [hlenA'] at hcase1
        omega
      have h1 : (match a.drop nka with
          | [] => [] | hh :: _ => [hh]) = [] :=
        List.length_eq_zero_iff.mp hmatch0
      have h2 : a.drop nka = [] := (match_nil_iff nka a).mp h1
      have h3 : nka = a.length := by
        have h4 : nka ≤ a.length := List.Sublist.length_le
          (List.takeWhile_sublist (fun x => decide (x < k)))
        have h5 : (a.drop nka).length = a.length - nka := by
          rw [List.length_drop]
        rw [h2] at h5
        simp at h5
        omega
      -- all entries of a are < k, so the k'-takeWhile takes everything
      have htk : a.takeWhile (· < k) = a := by
        rw [takeWhile_eq_take_self k a, ← hnka, h3, List.take_length]
      have hpref : a.takeWhile (· < k) <+: a.takeWhile (· < k') :=
        takeWhile_prefix_of_le k k' a h
      rw [htk] at hpref
      have h6 : (a.takeWhile (· < k')).length ≤ a.length :=
        List.Sublist.length_le (List.takeWhile_sublist (fun x => decide (x < k')))
      obtain ⟨t, ht2⟩ := hpref
      have h7 := congrArg List.length ht2
      rw [List.length_append] at h7
      have h8l : t.length = 0 := by omega
      have h8 : t = [] := List.length_eq_zero_iff.mp h8l
      have hnka' : (a.takeWhile (· < k')).length = a.length := by
        rw [← ht2, h8, List.append_nil]
      have ha'eq : a' = a := by
        rw [ha', kcut_struct k' a, hnka', List.take_length]
        have h9 : a.drop a.length = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
        rw [h9]
        simp
      have h10 : a'.length = (kcut k a).length := by
        rw [ha'eq, hlenA', hmatch0, h3, Nat.add_zero]
      omega
  · -- |A| = |B|: A = B
    refine Or.inr ?_
    have h1 := hBApref_of_le hEq.ge
    rw [h1, ← hEq, List.take_length]
  · -- |A| > |B|: the tie at |B| with the longer A
    refine Or.inl ?_
    unfold profileLT
    refine Or.inr ⟨?_, ?_⟩
    · have hmin : min (kcut k a).length (kcut k b).length
          = (kcut k b).length := Nat.min_eq_right hBA.le
      have h1 := hBApref_of_le hBA.le
      rw [hmin, h1.symm, List.take_length]
    · exact hBA


end LeanNbadet.Determinize.Soundness
