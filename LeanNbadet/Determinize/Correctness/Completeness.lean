import LeanNbadet.Determinize.Correctness.Packaging

/-!
# WP-E — completeness (`lem:dpa_to_nba`, thesis det:1536–1953)

The thesis-literal route: witness extraction (E0), the run-DAG (E1),
`good(i)` and `lem:goodpieces` (E2), and the checkpoint-DAG/König finale
(E3).  This module starts with E0's groundwork.
-/

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- Nothing lies to the left of position `0`, so the left union at `0` is
    empty. -/
lemma leftUnion_zero {poolSize : ℕ} (c : Component Q poolSize)
    (h : 0 < c.arity) :
    leftUnion c ⟨0, h⟩ = ∅ := by
  rw [leftUnion]
  ext q
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j
  omega

/-- **The reduced successors of the leftmost position are always nonempty:**
    `Δ(S_0) = image(S_0) \ image(∅) = image(S_0)`, nonempty by the
    component's nonemptiness and NBA totality. -/
lemma reducedSucc_zero_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (reducedSucc nba c ⟨0, c.arity_pos⟩ x).Nonempty := by
  obtain ⟨q, hq⟩ := c.nonempty ⟨0, c.arity_pos⟩
  obtain ⟨q', hq'⟩ := htotal q x
  refine ⟨q', ?_, ?_⟩
  · rw [LTS.mem_setImage]
    exact ⟨q, hq, hq'⟩
  · rw [leftUnion_zero c c.arity_pos]
    intro hmem
    rw [LTS.mem_setImage] at hmem
    obtain ⟨r, hr, -⟩ := hmem
    exact hr

/-- **Rank `0` is never red** (for total NBAs with nonempty slices).  The
    leftmost parent's reduced successors are nonempty, so a nonempty entry
    precedes — or is — the rank-`0` right child; it is therefore either
    held/emitted directly or absorbed into a later consolidation, and in
    both cases rank `0` (the minimum) survives `prune`. -/
lemma zero_not_red [Fintype Q] (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    0 ∉ (prune (step nba c x)).red := by
  by_cases h0 : ∃ p : Fin c.arity, (c.rank p : ℕ) = 0
  swap
  · -- no rank-0 parent: rank 0 does not appear in the pre-slice at all
    intro hred
    simp only [prune, Set.mem_setOf_eq] at hred
    have hmem : (0 : ℕ) ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).imgAlphaHat :=
      (List.mem_filter.mp hred).1
    obtain ⟨e, he, her⟩ := imgAlphaHat_rank_of_entry (step nba c x) 0 hmem
    rcases step_entry_shape nba c x e he with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have hpool : 0 < poolSize + (p : ℕ) := by
        have := (c.rank ⟨0, c.arity_pos⟩).isLt
        omega
      exact hpool.ne' her
    · exact h0 ⟨p, her⟩
  obtain ⟨k₀, hk₀⟩ := h0
  have hb : 2 * (k₀ : ℕ) + 1 < (step nba c x).length := by
    rw [step_length]
    have := k₀.isLt
    omega
  set e_b : PreEntry Q := ⟨rightChild nba c k₀ x, 0⟩ with heb
  have hget : (step nba c x)[2 * (k₀ : ℕ) + 1]'hb = e_b := by
    rw [step_entry_rightChild nba c x k₀ hb, heb]
    exact congrArg (fun r => (⟨rightChild nba c k₀ x, r⟩ : PreEntry Q)) hk₀
  by_cases hne_b : e_b.s.Nonempty
  · -- the rank-0 entry is nonempty: it survives directly (rank ≤ 0)
    have hmem_b : e_b ∈ step nba c x := by
      rw [← hget]
      exact List.getElem_mem hb
    obtain ⟨e', he'mem, _, he'r⟩ :=
      nonempty_entry_survives_prune_rank_le (step nba c x) e_b hmem_b hne_b
    have he'r0 : e'.r = 0 := by
      have : e_b.r = 0 := rfl
      omega
    have hmem0 : (0 : ℕ) ∈ (prune (step nba c x)).slice.map (·.r) :=
      List.mem_map.mpr ⟨e', he'mem, he'r0⟩
    rintro hred
    simp only [prune, Set.mem_setOf_eq] at hred
    exact (of_decide_eq_true (List.mem_filter.mp hred).2) hmem0
  · -- the rank-0 entry is empty: find a nonempty entry before it and absorb
    have hfront : ∃ z ∈ (step nba c x).take (2 * (k₀ : ℕ) + 1), z.s.Nonempty := by
      by_cases hk0 : (k₀ : ℕ) = 0
      · -- position 1: the left sibling of the rank-0 entry must be nonempty
        have hfin : k₀ = ⟨0, c.arity_pos⟩ := Fin.ext hk0
        have hL : (leftChild nba c ⟨0, c.arity_pos⟩ x).Nonempty := by
          by_contra hLne
          have hLe : leftChild nba c ⟨0, c.arity_pos⟩ x = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp hLne
          have hRne : (rightChild nba c ⟨0, c.arity_pos⟩ x).Nonempty := by
            rw [Set.nonempty_iff_ne_empty]
            intro hR0
            have hΔne : reducedSucc nba c ⟨0, c.arity_pos⟩ x ≠ ∅ :=
              (reducedSucc_zero_nonempty nba c x htotal).ne_empty
            have hun := reducedSucc_eq_leftChild_union_rightChild nba c ⟨0, c.arity_pos⟩ x
            rw [hun, hLe, hR0, Set.empty_union] at hΔne
            exact hΔne rfl
          have heq : e_b.s = rightChild nba c ⟨0, c.arity_pos⟩ x := by
            rw [heb, hfin]
          exact hne_b (heq ▸ hRne)
        refine ⟨⟨leftChild nba c ⟨0, c.arity_pos⟩ x, poolSize + 0⟩, ?_, hL⟩
        rw [List.mem_take_iff_getElem]
        refine ⟨0, ?_, ?_⟩
        · rw [step_length]
          have := c.arity_pos
          omega
        · exact step_entry_leftChild nba c x ⟨0, c.arity_pos⟩ (by
            rw [step_length]
            have := c.arity_pos
            omega)
      · -- k₀ > 0: one of positions 0/1 is nonempty
        have hkpos : 1 ≤ (k₀ : ℕ) := by omega
        have hΔne : reducedSucc nba c ⟨0, c.arity_pos⟩ x ≠ ∅ :=
          (reducedSucc_zero_nonempty nba c x htotal).ne_empty
        have hun := reducedSucc_eq_leftChild_union_rightChild nba c ⟨0, c.arity_pos⟩ x
        by_cases hL : (leftChild nba c ⟨0, c.arity_pos⟩ x).Nonempty
        · refine ⟨⟨leftChild nba c ⟨0, c.arity_pos⟩ x, poolSize + 0⟩, ?_, hL⟩
          rw [List.mem_take_iff_getElem]
          refine ⟨0, ?_, ?_⟩
          · rw [step_length]
            have := c.arity_pos
            omega
          · exact step_entry_leftChild nba c x ⟨0, c.arity_pos⟩ (by
              rw [step_length]
              have := c.arity_pos
              omega)
        · have hLe : leftChild nba c ⟨0, c.arity_pos⟩ x = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp hL
          have hR : (rightChild nba c ⟨0, c.arity_pos⟩ x).Nonempty := by
            rw [Set.nonempty_iff_ne_empty]
            intro hR0
            rw [hun, hLe, hR0, Set.empty_union] at hΔne
            exact hΔne rfl
          refine ⟨⟨rightChild nba c ⟨0, c.arity_pos⟩ x,
            (c.rank ⟨0, c.arity_pos⟩ : ℕ)⟩, ?_, hR⟩
          rw [List.mem_take_iff_getElem]
          refine ⟨1, ?_, ?_⟩
          · rw [step_length]
            have := c.arity_pos
            omega
          · exact step_entry_rightChild nba c x ⟨0, c.arity_pos⟩ (by
              rw [step_length]
              have := c.arity_pos
              omega)
    have hdec : step nba c x =
        (step nba c x).take (2 * (k₀ : ℕ) + 1) ++ e_b ::
          (step nba c x).drop (2 * (k₀ : ℕ) + 2) := by
      conv_lhs => rw [← List.take_append_drop (2 * (k₀ : ℕ) + 1) (step nba c x)]
      rw [List.drop_eq_getElem_cons hb, hget]
    obtain ⟨x', hx'mem, hx'r⟩ := pruneWalk_absorb_of_later_empty
      ((step nba c x).take (2 * (k₀ : ℕ) + 1))
      ((step nba c x).drop (2 * (k₀ : ℕ) + 2))
      none [] ⟨[], [], []⟩ e_b hne_b hfront
    have hx'r0 : x'.r = 0 := by
      have : e_b.r = 0 := rfl
      omega
    have hmem0 : (0 : ℕ) ∈ (prune (step nba c x)).slice.map (·.r) := by
      refine List.mem_map.mpr ⟨x', ?_, hx'r0⟩
      show x' ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).sliceRev.reverse
      rw [hdec]
      exact hx'mem
    rintro hred
    simp only [prune, Set.mem_setOf_eq] at hred
    exact (of_decide_eq_true (List.mem_filter.mp hred).2) hmem0

/-- **The identity-strategy macro-state sequence from the canonical
    initial state** (the abstract run the DPA's states correspond to). -/
noncomputable def pipeSeq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) : ℕ → MacroStateAt Q :=
  macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne) w
    (htrans_of_total nba htotal w)

/-- The prune of the `n`-th pipeline transition (the object whose
    `domRank`/`green`/`red`/`priority` drive acceptance). -/
noncomputable def pipePrune [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) : PruneResult Q :=
  prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))

/-- **Pigeonhole:** if no fixed value `p < e` occurs infinitely often, then
    eventually the sequence is `≥ e`. -/
lemma eventually_ge_of_no_iio (f : ℕ → ℕ) (e : ℕ)
    (h : ∀ p < e, ¬ ∃ᶠ n in atTop, f n = p) :
    ∀ᶠ n in atTop, e ≤ f n := by
  have key : ∀ m, (∀ p < m, ¬ ∃ᶠ n in atTop, f n = p) →
      ∀ᶠ n in atTop, m ≤ f n := by
    intro m
    induction m with
    | zero => intro _; exact Filter.Eventually.of_forall (fun n => Nat.zero_le _)
    | succ m ih =>
      intro hm
      have hprev := ih (fun p hp => hm p (Nat.lt_succ_of_lt hp))
      have hm' : ∀ᶠ n in atTop, f n ≠ m :=
        Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
      exact (hprev.and hm').mono (fun n hn => by omega)
  exact key e h

end LeanNbadet.Determinize.Completeness
