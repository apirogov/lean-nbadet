/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Soundness.KNeverRed
public import LeanNbadet.Determinize.Correctness.Soundness.Engine

/-!
# Soundness: room bound and main theorems (det:1508–1537)

## Contents
- `soundness_green_pre` and `soundnessσ` (steps 3+4 assembly).
- `nba_to_dpaσ`: the σ-general soundness theorem.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **The priority pre-property of `soundnessσ`:** after `i₀`, (1)
    `domRank = k` with some active rank gives priority `2k`, and (2) any
    priority `≠ 2k` is `> 2k`.  Extracted from `soundnessσ`. -/
private lemma soundness_green_pre (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (ms0 : MacroStateAt Q)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i₀ : ℕ) (hi₀_pos : 1 ≤ i₀)
    (h_kill_red_gen : ∀ i ≥ i₀,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k →
      k ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red →
      False)
    (hdom_ev : ∀ i ≥ i₀, k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).domRank)
    (hpool_ev : ∀ i ≥ i₀, k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize)
    (priority : ℕ → ℕ)
    (hpriority : ∀ i, priority i =
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority) :
    ∃ i₀', ∀ i ≥ i₀',
      ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k →
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red ≠ ∅ →
        priority i = 2 * k + 2) ∧
      (priority i ≠ 2 * k + 2 → priority i > 2 * k + 2) := by
    refine ⟨i₀, fun i hi => ?_⟩
    have hprio_i : priority i =
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority := by
        rw [hpriority i]
    have hdom : k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank :=
        hdom_ev i (by omega)
    have h_kill_red := h_kill_red_gen i hi
    refine ⟨?_, ?_⟩
    · -- GOAL 1: domRank = k with some active rank (red ≠ ∅) → priority = 2k+2.
      intro hdomeq hredne
      by_cases hgreen : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank
          ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).green
      · rw [hpriority i]
        rw [priority_eq_two_domRank_add_two_of_green
            (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hgreen, hdomeq]
      · rcases red_or_A_empty_of_domRank_eq
          (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) k hdomeq
            (by rw [← hdomeq]; exact hgreen) with hk_red | hAempty
        · exact (h_kill_red hdomeq hk_red).elim
        · obtain ⟨hgE, hrE, hk1⟩ := hAempty
          exact absurd hrE hredne
    · -- GOAL 2: after i₀, if priority ≠ 2k then priority > 2k.
      intro hne
      rw [hpriority i] at hne ⊢
      -- The A = ∅ case first: there domRank is the default 2|Q|+1, and the
      -- A = ∅ priority branch 2·(max img(α̂)+1)+1 exceeds 2·poolSize ≥ 2k
      -- (hpool_ev, since i ≥ i₀ ≥ N₂).
      by_cases hAe : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).green = ∅
          ∧ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red = ∅
      · have hprio_gt : 2 * (macroStateSeqσ nba σs ms0 w htrans i).poolSize + 2
            < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority :=
          priority_gt_two_poolSize_add_two_of_A_empty nba
            (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) hAe.1 hAe.2
        have hpool := hpool_ev i (by omega)
        omega
      · -- A ≠ ∅: the dominating rank is an active rank (min A ∈ A), hence a
        -- step rank < poolSize + arity ≤ 2|Q| — off the default.
        have hD : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank < 2 *
            Fintype.card Q + 1 := by
          by_cases hG0 : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).green
              = ∅
          · -- green empty: red must be nonempty (else hAe is contradicted)
            have hRne :
                (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red.Nonempty :=
                by
              by_contra hR0
              exact hAe ⟨hG0, Set.not_nonempty_iff_eq_empty.mp hR0⟩
            obtain ⟨v, hv⟩ := hRne
            have hvlt := active_rank_lt_step nba
              (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) v (Or.inr hv)
            have hle :=
                domRank_le_of_red (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) v hv
            have hpc := macroStateSeqσ_poolSize_le_card nba σs ms0 w htrans i (by omega)
            have har := Component.arity_le_card
              (macroStateSeqσ nba σs ms0 w htrans i).comp
            omega
          · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hG0
            have hvlt := active_rank_lt_step nba
              (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) v (Or.inl hv)
            have hle :=
                domRank_le_of_green (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) v
                    hv
            have hpc := macroStateSeqσ_poolSize_le_card nba σs ms0 w htrans i (by omega)
            have har := Component.arity_le_card
              (macroStateSeqσ nba σs ms0 w htrans i).comp
            omega
        by_cases hdom_eq :
            (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k
        · -- domRank = k.  If green: priority = 2*k+2 (contradicts hne).  If red:
          -- h_kill_red rules it out.
          by_cases hgreen :
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank ∈
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).green
          · -- Green: priority = 2*k+2, contradicting hne
            exfalso
            have hprio :
                (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority = 2 *
                k + 2 :=
              (priority_eq_two_domRank_add_two_of_green
                (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hgreen).trans
                (congrArg (fun r => 2 * r + 2) hdom_eq)
            exact hne hprio
          · -- Red: k = 0 trivial; else h_kill_red or the A-∅ edge (k = 2|Q|+1,
            -- contradicting hD since domRank = k there).
            rcases red_or_A_empty_of_domRank_eq
                (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) k hdom_eq
                  (by rw [← hdom_eq]; exact hgreen) with hk_red | hAempty
            · exact (h_kill_red hdom_eq hk_red).elim
            · -- A = ∅ edge: k = 2|Q|+1 contradicts hD (domRank = k there).
              obtain ⟨hgE, hrE, hk1⟩ := hAempty
              omega
        · -- domRank > k: priority ≥ 2*domRank + 1 ≥ 2*(k+1)+1 > 2*k+2
          have hdom_gt : k <
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank := by
              omega
          have hprio_lb : 2 *
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank + 1 ≤
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority :=
            priority_ge_two_domRank_add_one
                (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hD
          omega


/-- **Soundness (det:1454–1536): if the NBA accepts `w`, the DPA accepts `w`.**

    This theorem assembles the four proof steps:
    1. Profile monotonicity (`hmono`): profiles get lex-smaller at each step.
    2. Profile stabilization (`profileAt_stabilizes`): k-cuts stabilize after `i₀`.
    3. Last rank ≥ k (`step3_4_combined`): after stabilization, the last rank
       in the k-cut is ≥ k (the rank is "active").
    4. Conclusion (`soundness_conclusion`): rank `k` is active i.o. and never
       red → priority `2k` is the smallest i.o. priority → DPA accepts.

    `hmono` is discharged from `hmono_lemma` (room-free: needs only
    `hdomrank_ge_k`); the two room bounds are supplied INSIDE (thesis step 3:
    `poolSize_ge_k_eventuallyσ` — the regime kill — derives the pool bound
    from the eventual domination, and `frozen_of_arity_geσ` converts it to
    the frozen count), so the
    remaining hypotheses are exactly the thesis's: the eventual
    `domRank ≥ k` and `k` being the *smallest infinitely-occurring dominating
    rank* (det:1441).  No positivity hypothesis on `k` is needed — the engine
    is uniform in `k` (the thesis's 1-based ranks make `k ≥ 1` definitional
    there; our 0-based model covers `k = 0` through the same machinery).
    The "k is active i.o." half runs on the i.o.-hits: at a hit, `A = ∅`
    would force the default `2|Q|+1` dominating rank (≠ k, since a hit at
    `i ≥ 1` bounds `k ≤ 2|Q|`), so `k = min A ∈ A`; `k ∈ red` is killed by
    the k-never-red engine; hence `k ∈ green` and priority `2k`.
    The theorem is kernel-checked; see `scripts/check-quality.sh` for the
    pinned build and linter gate. -/
theorem soundnessσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ)
    (hdomrank_ge_k : ∃ N, ∀ i ≥ N,
      k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank)
    -- k is the smallest infinitely-occurring dominating rank (thesis
    -- det:1441): it occurs as the dominating rank infinitely often.
    (hk_hits : ∀ d, ∃ i ≥ d,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k) :
    -- The smallest infinitely-often priority is even.
    ∃ m, (∀ j, ∃ i ≥ j,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority = m) ∧
      Even m ∧
      ∀ m' < m, ∃ i₀, ∀ i ≥ i₀,
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority ≠ m' := by
  obtain ⟨N₁, hN₁_pos, hdom_ev, hnr_ev⟩ :=
    k_never_red_packσ nba σs w haccept ms0 hinit htrans k hdomrank_ge_k
  obtain ⟨N₂, hpool_ev⟩ := poolSize_ge_k_eventuallyσ nba σs w haccept ms0 hinit htrans
    k hdomrank_ge_k
  obtain ⟨i₀, hi₀_N₁, hi₀_N₂⟩ : ∃ i₀, N₁ ≤ i₀ ∧ N₂ ≤ i₀ :=
    ⟨max N₁ N₂, le_max_left _ _, le_max_right _ _⟩
  have hi₀_pos : 1 ≤ i₀ := by omega
  have hdom_ev' : ∀ i ≥ i₀, k ≤
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank :=
    fun i hi => hdom_ev i (by omega)
  have hpool_ev' : ∀ i ≥ i₀, k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize :=
    fun i hi => hpool_ev i (by omega)
  have h_kill_red_gen : ∀ i ≥ i₀,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k →
      k ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red →
      False :=
    fun i hi hdom hred => hnr_ev i (by omega) hdom hred
  let priority :=
      fun i => (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority
  have hgreen_pre := soundness_green_pre nba σs w ms0 htrans k i₀ hi₀_pos
    h_kill_red_gen (fun i hi => hdom_ev' i (by omega)) (fun i hi => hpool_ev' i (by omega))
    priority (fun i => rfl)
  obtain ⟨i₀', hpre⟩ := hgreen_pre
  -- hgreen: priority 2k appears infinitely often — at a late HIT
  -- (domRank = k): A = ∅ would force the default dominating rank 2|Q|+1,
  -- but a hit at i ≥ 1 bounds k ≤ poolSize + arity ≤ 2|Q| — so A ≠ ∅,
  -- k = min A ∈ A; k ∈ red is impossible (h_kill_red); hence k ∈ green
  -- and priority = 2k+2 (GOAL 1's first clause).
  -- k ≤ 2|Q|: at a red ≠ ∅ step i ≥ max(N₁, 1), the eventual domination
  -- gives k ≤ domRank_i, and a red rank is an active rank < poolSize + arity
  -- ≤ 2|Q| (the default-disjunct is excluded by red ≠ ∅).
  have hA_io := red_ne_empty_ioσ nba σs w haccept ms0 hinit htrans
  have hk_le_card : k ≤ 2 * Fintype.card Q := by
    obtain ⟨i, hi_ge, hredne⟩ := hA_io (max N₁ 1)
    have hi1 : 1 ≤ i := by omega
    have hdom := hdom_ev i (by omega)
    have hle := domRank_le_poolSize_plus_arity_of_red_ne nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) hredne
    have hpc := macroStateSeqσ_poolSize_le_card nba σs ms0 w htrans i hi1
    have har := Component.arity_le_card (macroStateSeqσ nba σs ms0 w htrans i).comp
    omega
  have hgreen : ∀ j, ∃ i ≥ j, priority i = 2 * k + 2 := by
    intro j
    obtain ⟨i, hi_ge, hdom_eq⟩ := hk_hits (max (max j i₀) i₀')
    refine ⟨i, Nat.le_trans (Nat.le_max_left j i₀)
      (Nat.le_trans (Nat.le_max_left (max j i₀) i₀') hi_ge), ?_⟩
    set psi := step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) with hpsi
    by_cases hgreen : (prune psi).domRank ∈ (prune psi).green
    · unfold priority
      rw [priority_eq_two_domRank_add_two_of_green psi hgreen, hdom_eq]
    · rcases red_or_A_empty_of_domRank_eq psi k hdom_eq
          (by rw [← hdom_eq]; exact hgreen) with hk_red | hAempty
      · exact absurd (h_kill_red_gen i (by omega) hdom_eq hk_red)
          (by intro h; exact h.elim)
      · -- A = ∅ edge: k = 2|Q|+1 contradicts k ≤ 2|Q|
        obtain ⟨hgE, hrE, hkD⟩ := hAempty
        omega
  have hgreen_io : ∃ i₀', ∀ i ≥ i₀', priority i ≠ 2 * k + 2 → priority i > 2 * k + 2 :=
    ⟨i₀', fun i hi => (hpre i hi).2⟩
  exact soundness_conclusion priority k hgreen_io hgreen


/-- **NBA → DPA soundness (lem:nba_to_dpa), k-free:** the deliverable-level
    assembly.  The dominating rank `k` is EXTRACTED (`exists_domRank_kσ`,
    det:1441: the dominating-rank sequence is bounded, so the smallest
    infinitely-occurring value exists with eventual domination + i.o.-hits)
    and fed to `soundnessσ` — no `k`, `hdomrank_ge_k`, or `hk_hits` left for
    the caller.  Hypotheses: an accepting NBA run, the initial containment,
    and the transition-arity premise.  Strategies are pluggable by type
    (`identityMergeStrategy`, `maxCollapseStrategy`, …).

    `htrans` makes the thesis's implicit "the pruned slice is nonempty"
    premise explicit (`det:1308–1313` does not discuss the degenerate case):
    it is a theorem for total NBAs, and non-total NBAs are handled by
    `totalize` in the packaging layer (`DEVIATIONS.md`). -/
theorem nba_to_dpaσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∃ m, (∀ j, ∃ i ≥ j,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).priority = m) ∧
      Even m ∧
      ∀ m' < m, ∃ i₀, ∀ i ≥ i₀,
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).priority ≠ m' := by
  obtain ⟨k, ⟨N, hdom⟩, hhits⟩ := exists_domRank_kσ nba σs w haccept ms0 hinit
    htrans
  exact soundnessσ nba σs w haccept ms0 hinit htrans k ⟨N, hdom⟩ hhits


end LeanNbadet.Determinize.Soundness
