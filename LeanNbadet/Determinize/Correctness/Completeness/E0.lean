/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.ExecCorr
public import LeanNbadet.Prelim.Konig

/-!
# completeness E0 — witness extraction (def:dpanbadefs, det:1691–1707)

The rank-`k` witness and its regime: from an accepting NBA run, extract the
stage `i₀` and rank bound `k` at which the deterministic pipeline becomes
non-trivial.

## Contents
- `leftUnion_zero`, `reducedSucc_zero_nonempty`: the level-0 shape.
- `zero_not_red`: the rank-`0` set is never red.
- `exists_rank_witness`: E0 (def:dpanbadefs, det:1691–1707).
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

lemma leftUnion_zero {poolSize : ℕ} (c : Component Q poolSize)
    (h : 0 < c.arity) :
    RankTuple.leftUnion c.toRankTuple ⟨0, h⟩ = ∅ := by
  rw [RankTuple.leftUnion]
  ext q
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j
  omega

/-- **The reduced successors of the leftmost position are always nonempty:**
    `Δ(S_0) = image(S_0) \ image(∅) = image(S_0)`, nonempty by the
    component's nonemptiness and NBA totality. -/
lemma reducedSucc_zero_nonempty (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (reducedSucc nba c ⟨0, c.arity_pos⟩ x).Nonempty := by
  classical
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
    simp only [prune, Set.mem_ofPred_eq] at hred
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
    simp only [prune, Set.mem_ofPred_eq] at hred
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
      change x' ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).sliceRev.reverse
      rw [hdec]
      exact hx'mem
    rintro hred
    simp only [prune, Set.mem_ofPred_eq] at hred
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

/-- **The σ-general macro-state sequence from the canonical initial state**
    (the `pipeSeq` of an arbitrary merge strategy). -/
noncomputable def pipeSeqσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) : ℕ → MacroStateAt Q :=
  macroStateSeqσ nba σs (initialMacroState nba hne) w (htrans_of_total nba htotal w)

/-- The σ-general prune of the `n`-th pipeline transition. -/
noncomputable def pipePruneσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) : PruneResult Q :=
  prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))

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

/-- **E0 — witness extraction (σ-general, def:dpanbadefs, det:1691–1707).**  From an
    accepting priority sequence of the merged pipeline, extract the rank `k`
    witnessing acceptance.  The argument is merge-independent: it only uses
    the prune/step priority calculus and `zero_not_red`. -/
theorem exists_rank_witnessσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (hacc : ∃ e : ℕ, Even e
      ∧ (∃ᶠ n in atTop, (pipePruneσ nba σs hne htotal w n).priority = e)
      ∧ ∀ p < e, ¬ ∃ᶠ n in atTop, (pipePruneσ nba σs hne htotal w n).priority = p) :
    ∃ k : ℕ,
      (∃ᶠ n in atTop, (pipePruneσ nba σs hne htotal w n).domRank = k
        ∧ k ∈ (pipePruneσ nba σs hne htotal w n).green)
      ∧ (∀ᶠ n in atTop, ∀ r, r ∈ (pipePruneσ nba σs hne htotal w n).green
            ∪ (pipePruneσ nba σs hne htotal w n).red → k ≤ r)
      ∧ (k = 0 → ∀ n, k ∉ (pipePruneσ nba σs hne htotal w n).red)
      ∧ (0 < k → ∀ᶠ n in atTop, k ∉ (pipePruneσ nba σs hne htotal w n).red) := by
  classical
  obtain ⟨e, heven, hio, hno⟩ := hacc
  obtain ⟨k, hk2⟩ : ∃ k, e = 2 * k + 2 := by
    obtain ⟨m, hm⟩ := heven
    obtain ⟨n, hnprio⟩ := hio.exists
    have hpos : 0 < (pipePruneσ nba σs hne htotal w n).priority := by
      simpa only [pipePruneσ] using
        priority_pos (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))
    have hmpos : 0 < m := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ⟨k, by omega⟩
  -- (1) infinitely often: domRank = k and k green
  have hio_green : ∃ᶠ n in atTop, (pipePruneσ nba σs hne htotal w n).domRank = k
      ∧ k ∈ (pipePruneσ nba σs hne htotal w n).green := by
    refine hio.mono ?_
    intro n hn
    have hn' : (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).priority
        = e := by
      simpa only [pipePruneσ] using hn
    have hEven : Even
        (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).priority := by
      rw [hn']
      exact heven
    have hgr := (priority_even_iff_green
      (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).mp hEven
    have h2 := priority_eq_two_domRank_add_two_of_green
      (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n)) hgr
    have hdom : (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).domRank
        = k := by
      omega
    exact ⟨by simpa only [pipePruneσ] using hdom,
      by simpa only [pipePruneσ] using (hdom ▸ hgr)⟩
  -- (2) no rank below k is infinitely often active
  have hno_small : ∀ r < k, ¬ ∃ᶠ n in atTop,
      r ∈ (pipePruneσ nba σs hne htotal w n).green
        ∪ (pipePruneσ nba σs hne htotal w n).red := by
    intro r hrk hf
    have hf' : ∃ᶠ n in atTop,
        r ∈ (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).green
          ∪ (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).red := by
      refine hf.mono ?_
      intro n hn
      simpa only [pipePruneσ] using hn
    have hsmall : ∃ᶠ n in atTop,
        (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).priority < e := by
      refine hf'.mono ?_
      intro n hn
      have hle := priority_le_two_domRank_add_two_of_active
        (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n)) hn
      have hdisj : r ∈ (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).green
          ∨ r ∈ (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).red := by
        simpa only [Set.mem_union] using hn
      have hdom := hdisj.elim
        (domRank_le_of_green (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n)) r)
        (domRank_le_of_red (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n)) r)
      omega
    have hshort : ∃ᶠ n in atTop, (pipePruneσ nba σs hne htotal w n).priority < e := by
      refine hsmall.mono ?_
      intro n hn
      simpa only [pipePruneσ] using hn
    have hge := eventually_ge_of_no_iio
      (fun n => (pipePruneσ nba σs hne htotal w n).priority) e hno
    obtain ⟨n, h1, h2⟩ := (hshort.and_eventually hge).exists
    omega
  -- (3) eventually no rank below k is active
  have hno_active : ∀ᶠ n in atTop, ∀ r, r ∈ (pipePruneσ nba σs hne htotal w n).green
      ∪ (pipePruneσ nba σs hne htotal w n).red → k ≤ r := by
    have key : ∀ m, (∀ r < m, ¬ ∃ᶠ n in atTop,
          r ∈ (pipePruneσ nba σs hne htotal w n).green
            ∪ (pipePruneσ nba σs hne htotal w n).red) →
        ∀ᶠ n in atTop, ∀ r < m, r ∉ (pipePruneσ nba σs hne htotal w n).green
          ∪ (pipePruneσ nba σs hne htotal w n).red := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Filter.Eventually.of_forall (fun n r hr => absurd hr (Nat.not_lt_zero r))
      | succ m ih =>
        intro hm
        have h1 := ih (fun r hr => hm r (Nat.lt_succ_of_lt hr))
        have h2 : ∀ᶠ n in atTop, m ∉ (pipePruneσ nba σs hne htotal w n).green
            ∪ (pipePruneσ nba σs hne htotal w n).red :=
          Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
        exact (h1.and h2).mono (fun n hn r hr =>
          match Nat.lt_succ_iff_lt_or_eq.mp hr with
          | Or.inl hlt => hn.1 r hlt
          | Or.inr heq => heq ▸ hn.2)
    exact (key k hno_small).mono (fun n hn r hr =>
      le_of_not_gt (fun hlt => hn r hlt hr))
  refine ⟨k, hio_green, hno_active, ?_, ?_⟩
  · -- k = 0: never red
    intro hk0 n
    rw [hk0]
    exact zero_not_red nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n) htotal
  · -- 0 < k: k only finitely often red
    intro hkpos
    by_contra h
    have hfreq : ∃ᶠ n in atTop, k ∈ (pipePruneσ nba σs hne htotal w n).red :=
      (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
    have hodd : ∃ᶠ n in atTop,
        (pipePruneσ nba σs hne htotal w n).priority = 2 * k + 1 := by
      refine (hfreq.and_eventually hno_active).mono ?_
      intro n hn
      obtain ⟨hred, hna⟩ := hn
      have hred' : k ∈ (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).red := by
        simpa only [pipePruneσ] using hred
      have hkG : k ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n))).green :=
        not_mem_green_of_mem_red _ hred'
      have hdomle : (pipePruneσ nba σs hne htotal w n).domRank = k := by
        refine le_antisymm ?_ ?_
        · have := domRank_le_of_red
            (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n)) k hred'
          simpa only [pipePruneσ] using this
        · by_contra hlt
          have hlt' : (pipePruneσ nba σs hne htotal w n).domRank < k := lt_of_not_ge hlt
          have hmemA := domRank_mem_green_or_red_of_red
            (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n)) hred'
          have hmemA' : (pipePruneσ nba σs hne htotal w n).domRank
              ∈ (pipePruneσ nba σs hne htotal w n).green
                ∪ (pipePruneσ nba σs hne htotal w n).red := by
            simpa only [pipePruneσ] using hmemA
          exact (not_le_of_gt hlt') (hna _ hmemA')
      have hformula : (pipePruneσ nba σs hne htotal w n).priority
          = 2 * (pipePruneσ nba σs hne htotal w n).domRank + 1 := by
        have := priority_eq_of_domRank_red
          (step nba ((pipeSeqσ nba σs hne htotal w) n).comp (w n)) (hdomle.symm ▸ hred')
        simpa only [pipePruneσ] using this
      rw [hformula, hdomle]
    exact hno (2 * k + 1) (by omega) hodd

/-- **E0 — witness extraction (def:dpanbadefs, det:1691–1707).**  From DPA acceptance, extract
    the rank `k` witnessing acceptance: `k` is infinitely often the dominating
    rank and green; no rank `< k` is infinitely often active; and `k` is
    finitely often red — for `k = 0` even never red (`zero_not_red`). -/
theorem exists_rank_witness [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (hacc : ωAcceptor.Accepts
      (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)) w) :
    ∃ k : ℕ,
      (∃ᶠ n in atTop, (pipePrune nba hne htotal w n).domRank = k
        ∧ k ∈ (pipePrune nba hne htotal w n).green)
      ∧ (∀ᶠ n in atTop, ∀ r, r ∈ (pipePrune nba hne htotal w n).green
            ∪ (pipePrune nba hne htotal w n).red → k ≤ r)
      ∧ (k = 0 → ∀ n, k ∉ (pipePrune nba hne htotal w n).red)
      ∧ (0 < k → ∀ᶠ n in atTop, k ∉ (pipePrune nba hne htotal w n).red) := by
  obtain ⟨e, heven, hio, hno⟩ := hacc
  have hprio := prioSeq_eq_pipeline nba htotal hne w
  refine exists_rank_witnessσ nba (identityMergeStrategy Q) hne htotal w ⟨e, heven, ?_, ?_⟩
  · refine hio.mono ?_
    intro n hn
    have h : (pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).priority
        = (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w n := by
      simpa only [pipePruneσ, pipeSeqσ] using (hprio n).symm
    rw [h]
    exact hn
  · intro p hp hf
    apply hno p hp
    refine hf.mono ?_
    intro n hn
    have h : (pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).priority
        = (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w n := by
      simpa only [pipePruneσ, pipeSeqσ] using (hprio n).symm
    rw [← h]
    exact hn


end LeanNbadet.Determinize.Completeness
