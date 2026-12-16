/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linter.Style

/-!
# König's lemma (finite-set form) — shared by split-tree (←) and Phase 5

If each `S i` is nonempty and finite, and every element of `S (i + 1)` has an
`R i`-predecessor in `S i`, then there is an infinite chain `f` with
`f i ∈ S i` and `R i (f i) (f (i + 1))`. Standard "extendable + finite-max".

Thesis: the König step inside `lem:dpa_to_nba` (det:1943–1951).
-/

@[expose] public section

namespace LeanNbadet

private lemma finite_max (A : Set α) (hAfin : A.Finite) (f : α → ℕ) :
    ∃ J, ∀ a ∈ A, f a < J := by
  have hImg : (f '' A).Finite := hAfin.image f
  classical
  refine ⟨(Set.Finite.toFinset hImg).sup id + 1, fun a ha => ?_⟩
  have hFa : f a ∈ Set.Finite.toFinset hImg :=
    (Set.Finite.mem_toFinset hImg).mpr ⟨a, ha, rfl⟩
  exact Nat.lt_succ_of_le ((Set.Finite.toFinset hImg).le_sup (f := id) hFa)

/-- `p` is a valid prefix from level `i` to level `j ≥ i` (within `S`).

    **Why a bundled structure?** The four conditions (head, last, step, inS) are
    packed into one predicate so that negation stays *atomic*: `¬IsPrefix` is
    one clean statement, not a cascade of implications. This matters in the
    proof-by-contradiction below (`extendable_exists`), where `push Not` pushes
    a negation through quantifiers — if the inner formula were a flat `∧`-chain,
    `push Not` would decompose it into a tangle of implications that's hard to
    use. Bundling into `IsPrefix` makes `push Not` stop cleanly. -/
structure IsPrefix (S : ℕ → Set α) (R : ℕ → α → α → Prop) (p : ℕ → α) (i j : ℕ) :
    Prop where
  head : p i ∈ S i
  last : p j ∈ S j
  step : ∀ k, i ≤ k → k < j → R k (p k) (p (k + 1))
  inS  : ∀ k, i ≤ k → k ≤ j → p k ∈ S k

theorem IsPrefix.mono {S : ℕ → Set α} {R : ℕ → α → α → Prop} {p : ℕ → α}
    {i j : ℕ} (h : IsPrefix S R p i j) {k : ℕ} (hik : i ≤ k) (hkj : k ≤ j) :
    IsPrefix S R p i k :=
  ⟨h.head, h.inS k hik hkj, fun n hin hnk => h.step n hin (lt_of_lt_of_le hnk hkj),
   fun n hin hnk => h.inS n hin (le_trans hnk hkj)⟩

theorem IsPrefix.tail {S : ℕ → Set α} {R : ℕ → α → α → Prop} {p : ℕ → α}
    {i j : ℕ} (h : IsPrefix S R p i j) {k : ℕ} (hik : i ≤ k) (hkj : k ≤ j) :
    IsPrefix S R p k j :=
  ⟨h.inS k hik hkj, h.last, fun n hkn hnj => h.step n (le_trans hik hkn) hnj,
   fun n hkn hnj => h.inS n (le_trans hik hkn) hnj⟩

/-- Any `qj ∈ S j` has, for each `i ≤ j`, a prefix from level `i` to `qj`. -/
theorem ancestor {α : Type*} (S : ℕ → Set α) (R : ℕ → α → α → Prop)
    (hR : ∀ i q', q' ∈ S (i + 1) → ∃ q ∈ S i, R i q q') :
    ∀ (j : ℕ) (qj : α), qj ∈ S j → ∀ i, i ≤ j →
      ∃ p : ℕ → α, p i ∈ S i ∧ p j = qj ∧ IsPrefix S R p i j := by
  intro j
  induction j with
  | zero =>
    intro qj hqj i hij
    have hi0 : i = 0 := by omega
    subst hi0
    have hpI : IsPrefix S R (fun _ : ℕ => qj) 0 0 :=
      ⟨hqj, hqj, fun _ _ _ => by omega,
       fun k _ _ => by cases k with | zero => exact hqj | _ => omega⟩
    exact ⟨fun _ => qj, hqj, rfl, hpI⟩
  | succ j ih =>
    intro qj hqj i hij
    obtain ⟨q, hqS, hRq⟩ := hR j qj hqj
    by_cases hii : i = j + 1
    · subst hii
      have hpI : IsPrefix S R (fun _ : ℕ => qj) (j + 1) (j + 1) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qj ∈ S (j + 1); exact hqj
        · show qj ∈ S (j + 1); exact hqj
        · exact fun _ _ _ => by omega
        · exact fun k hik hkj => by cases Nat.le_antisymm hkj hik; exact hqj
      exact ⟨fun _ => qj, hqj, rfl, hpI⟩
    · have hij' : i ≤ j := by omega
      obtain ⟨p, hpiS, hpj, hpIP⟩ := ih q hqS i hij'
      refine ⟨fun k => if k ≤ j then p k else qj, ?_, ?_, ?_⟩
      · change (if i ≤ j then p i else qj) ∈ S i
        rw [ite_eq_left hij']; exact hpiS
      · change (if (j + 1) ≤ j then p (j + 1) else qj) = qj
        rw [ite_eq_right (by omega : ¬ (j + 1 ≤ j))]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · show (if i ≤ j then p i else qj) ∈ S i
          rw [ite_eq_left hij']; exact hpIP.head
        · show (if (j + 1) ≤ j then p (j + 1) else qj) ∈ S (j + 1)
          rw [ite_eq_right (by omega)]; exact hqj
        · intro k hik hkj
          show R k (if k ≤ j then p k else qj) (if k + 1 ≤ j then p (k + 1) else qj)
          by_cases hkj2 : k + 1 ≤ j
          · rw [ite_eq_left (by omega : k ≤ j), ite_eq_left hkj2]
            exact hpIP.step k hik (by omega)
          · rw [ite_eq_left (by omega : k ≤ j), ite_eq_right hkj2]
            obtain rfl : k = j := by omega
            rw [hpj]; exact hRq
        · intro k hik hkj
          by_cases hkj2 : k ≤ j
          · show (if k ≤ j then p k else qj) ∈ S k
            rw [ite_eq_left hkj2]; exact hpIP.inS k hik hkj2
          · obtain rfl : k = j + 1 := by omega
            show (if (j + 1) ≤ j then p (j + 1) else qj) ∈ S (j + 1)
            rw [ite_eq_right (by omega)]; exact hqj

/-- `q` at level `i` is **extendable**: it can reach every future level `j ≥ i`
    via a valid prefix. In natural language: "there is no dead end starting from
    `q` — it's on an infinite branch of the reachability tree."

    This is the concept that makes König work: instead of trying to build the
    full chain at once, we first prove extendable states *exist* at every level
    (finite-max contradiction), then chain them together (dependent choice). -/
def Extendable (S : ℕ → Set α) (R : ℕ → α → α → Prop) (i : ℕ) (q : α) : Prop :=
  q ∈ S i ∧ ∀ j, i ≤ j → ∃ p : ℕ → α, p i = q ∧ IsPrefix S R p i j

/-- **König crux (Step 1):** every level has an extendable state.

    *Proof by contradiction (finite-max argument):*
    Suppose NO state at level `i` is extendable. Then each state `q` has a
    "bad level" `j(q)` — a level it cannot reach (no valid prefix from `q` to
    `j(q)`). Since level `i` has finitely many states (because `Q` is finite),
    the finitely-many bad levels are bounded above by some `J` (`finite_max`).
    But `S(J)` is nonempty → take `qJ` → it has an ancestor `q*` at level `i`
    (via `ancestor`) → `q*` reaches level `J` (via the prefix from `ancestor`)
    → restrict that prefix to `q*`'s bad level `j(q*) < J` → `q*` *does* reach
    `j(q*)` → contradicts the bad level. ∎ -/
private theorem extendable_exists {α : Type*} (S : ℕ → Set α) (R : ℕ → α → α → Prop)
    (hR : ∀ i q', q' ∈ S (i + 1) → ∃ q ∈ S i, R i q q')
    (hS : ∀ i, (S i).Nonempty) (hSfin : ∀ i, (S i).Finite) (i : ℕ) :
    ∃ q, Extendable S R i q := by
  by_contra h
  push Not at h
  classical
  have hbad : ∀ q, q ∈ S i →
      ∃ j, i ≤ j ∧ ∀ (p : ℕ → α), p i = q → ¬ IsPrefix S R p i j := by
    intro q hqS
    have hne : ¬ Extendable S R i q := h q
    simp only [Extendable, not_and] at hne
    have hne2 := hne hqS; push Not at hne2; exact hne2
  obtain ⟨J, hJ⟩ := finite_max (S i) (hSfin i)
    (fun q => if h : q ∈ S i then (hbad q h).choose else 0)
  obtain ⟨qJ, hqJ⟩ := hS J
  have hijJ : i ≤ J := by
    obtain ⟨qi, hqi⟩ := hS i
    have hJqi := hJ qi hqi; rw [dite_eq_left hqi] at hJqi
    have hge : i ≤ (hbad qi hqi).choose := (hbad qi hqi).choose_spec.1
    omega
  obtain ⟨p, hpiS, hpJ, hpIP⟩ := ancestor S R hR J qJ hqJ i hijJ
  have hjBge : i ≤ (hbad (p i) hpiS).choose := (hbad (p i) hpiS).choose_spec.1
  have hjBbad := (hbad (p i) hpiS).choose_spec.2
  have hjBlt : (hbad (p i) hpiS).choose < J := by
    have := hJ (p i) hpiS; rw [dite_eq_left hpiS] at this; exact this
  exact hjBbad p rfl
    (hpIP.mono hjBge (Nat.le_of_lt hjBlt))

/-- **König Step 2:** an extendable state has an extendable successor.

    Same finite-max argument, localized to the children set
    `C = {q' ∈ S(i+1) | R i q q'}`: if no child is extendable, each child has
    a bad level; children are finite; bad levels bounded; `q`'s own
    extendability gives a prefix to a level beyond the bound → that prefix
    passes through some child → the child has a descendant beyond its bad level
    → contradiction. -/
private theorem extendable_step {α : Type*} (S : ℕ → Set α) (R : ℕ → α → α → Prop)
    (_hR : ∀ i q', q' ∈ S (i + 1) → ∃ q ∈ S i, R i q q')
    (_hS : ∀ i, (S i).Nonempty) (hSfin : ∀ i, (S i).Finite)
    {i : ℕ} {q : α} (hext : Extendable S R i q) :
    ∃ q', q' ∈ S (i + 1) ∧ R i q q' ∧ Extendable S R (i + 1) q' := by
  obtain ⟨hqS, hall⟩ := hext
  by_contra hc
  push Not at hc
  classical
  let C : Set α := {q' ∈ S (i + 1) | R i q q'}
  have hCfin : C.Finite := (hSfin (i + 1)).subset fun _ h => h.1
  have hbad : ∀ (q' : α), q' ∈ C →
      ∃ j, i + 1 ≤ j ∧ ∀ (p : ℕ → α), p (i + 1) = q' → ¬ IsPrefix S R p (i + 1) j := by
    intro q' hqC
    obtain ⟨hqS', hRq'⟩ := hqC
    have hne : ¬ Extendable S R (i + 1) q' := hc q' hqS' hRq'
    simp only [Extendable, not_and] at hne
    have hne2 := hne hqS'; push Not at hne2; exact hne2
  obtain ⟨J, hJ⟩ := finite_max C hCfin
    (fun q' => if h : q' ∈ C then (hbad q' h).choose else 0)
  obtain ⟨p1, hp1i, hp1IP⟩ := hall (i + 1) (by omega : i ≤ i + 1)
  have hRq1 : R i q (p1 (i + 1)) := by
    have := hp1IP.step i (by omega : i ≤ i) (by omega : i < i + 1)
    rw [hp1i] at this; exact this
  have hq1C : p1 (i + 1) ∈ C := ⟨hp1IP.last, hRq1⟩
  have hJeig : i + 1 ≤ J := by
    have hJq1 := hJ (p1 (i + 1)) hq1C; rw [dite_eq_left hq1C] at hJq1
    have hge : i + 1 ≤ (hbad (p1 (i + 1)) hq1C).choose :=
      (hbad (p1 (i + 1)) hq1C).choose_spec.1
    omega
  obtain ⟨pJ, hpJi, hpJIP⟩ := hall J (by omega : i ≤ J)
  have hRq1' : R i q (pJ (i + 1)) := by
    have := hpJIP.step i (by omega : i ≤ i) (by omega : i < J)
    rw [hpJi] at this; exact this
  have hq1'C : pJ (i + 1) ∈ C :=
    ⟨hpJIP.inS (i + 1) (by omega : i ≤ i + 1) (by omega : i + 1 ≤ J), hRq1'⟩
  have hjBge : i + 1 ≤ (hbad (pJ (i + 1)) hq1'C).choose :=
    (hbad (pJ (i + 1)) hq1'C).choose_spec.1
  have hjBbad := (hbad (pJ (i + 1)) hq1'C).choose_spec.2
  have hjBlt : (hbad (pJ (i + 1)) hq1'C).choose < J := by
    have := hJ (pJ (i + 1)) hq1'C; rw [dite_eq_left hq1'C] at this; exact this
  have tail := hpJIP.tail (by omega : i ≤ i + 1) (by omega : i + 1 ≤ J)
  exact hjBbad pJ rfl (tail.mono hjBge (Nat.le_of_lt hjBlt))

/-- **König Step 3 (dependent choice):** the infinite chain.

    From Steps 1 + 2 (every level has an extendable state, and every extendable
    state has an extendable successor), build the chain by iterative choice:
    `f(0)` = some extendable state at level 0; `f(n+1)` = some extendable
    successor of `f(n)`. Uses `Classical.epsilon` (Hilbert choice: "pick *some*"
    element satisfying the predicate). The pattern-match equations are
    definitionally true, so `epsilon_spec` connects the chain to the predicates. -/
noncomputable def konigChain {α : Type*} [Nonempty α]
    (S : ℕ → Set α) (R : ℕ → α → α → Prop)
    (hstep : ∀ i q, Extendable S R i q →
      ∃ q', q' ∈ S (i + 1) ∧ R i q q' ∧ Extendable S R (i + 1) q') :
    ℕ → α
  | 0 => Classical.epsilon (Extendable S R 0)
  | n + 1 =>
    Classical.epsilon (fun q' => q' ∈ S (n + 1) ∧ R n (konigChain S R hstep n) q'
                                 ∧ Extendable S R (n + 1) q')

theorem konig_finite {α : Type*} (S : ℕ → Set α) (R : ℕ → α → α → Prop)
    (hS : ∀ i, (S i).Nonempty) (hSfin : ∀ i, (S i).Finite)
    (hR : ∀ i q', q' ∈ S (i + 1) → ∃ q ∈ S i, R i q q') :
    ∃ f : ℕ → α, (∀ i, f i ∈ S i) ∧ (∀ i, R i (f i) (f (i + 1))) := by
  have : Nonempty α := ⟨(hS 0).choose⟩
  have hext : ∀ i, ∃ q, Extendable S R i q :=
    fun i => extendable_exists S R hR hS hSfin i
  have hstep : ∀ i q, Extendable S R i q →
      ∃ q', q' ∈ S (i + 1) ∧ R i q q' ∧ Extendable S R (i + 1) q' :=
    fun _ _ h => extendable_step S R hR hS hSfin h
  have hfExt : ∀ i, Extendable S R i (konigChain S R hstep i) := by
    intro i
    induction i with
    | zero => exact Classical.epsilon_spec (hext 0)
    | succ i ih =>
      have hspec := Classical.epsilon_spec (hstep i (konigChain S R hstep i) ih)
      change Extendable S R (i + 1)
        (Classical.epsilon fun q' => q' ∈ S (i + 1) ∧ R i (konigChain S R hstep i) q'
                                   ∧ Extendable S R (i + 1) q')
      exact hspec.right.right
  refine ⟨konigChain S R hstep, fun i => (hfExt i).left, fun i => ?_⟩
  have := Classical.epsilon_spec (hstep i (konigChain S R hstep i) (hfExt i))
  exact this.right.left

end LeanNbadet
