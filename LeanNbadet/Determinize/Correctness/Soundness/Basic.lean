/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import LeanNbadet.Determinize.Component
public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.MergeTheory
public import LeanNbadet.Determinize.Normalize
public import LeanNbadet.Determinize.PruneFacts
public import LeanNbadet.Determinize.ComponentOf
public import LeanNbadet.Determinize.Correctness.ProfileTheory
public import LeanNbadet.Determinize.Correctness.RankTree
public import LeanNbadet.Determinize.Correctness.StepCtx
public import LeanNbadet.Determinize.Correctness.Hpsi
public import Mathlib.Data.List.TakeWhile

/-!
# Soundness: run tracking and the σ construction (det:1428–1448)

The soundness proof tracks an accepting NBA run through the macro-state levels
and shows the DPA emits even priority infinitely often (det:1423–1537).

## Contents
- The accepting run extraction (`acceptingRun`, `acceptingRun_start/trans/inf_accept`).
- The σ-general construction sequence (`macroStateSeqσ`) and its pool-size facts.
- The run-containment invariant `run_containmentσ` (det:1432–1433) and the
  σ transition identity `macroTransition_Q_t_eq`.
- `profileAt_hboundedσ`, `soundness_conclusion`, and the i.o. left-child visit
  lemma.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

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
  change (Classical.choose haccept) 0 ∈ nba.start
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
/-! ## The σ-general construction sequence -/

/-- **The σ-general macro-state sequence (det:1429–1430):** the construction
    parametrized by a merge strategy — at each step the pipeline
    `step → prune → merge (σ) → normalize` produces the next macro-state.
    The identity strategy recovers the Muller–Schupp sequence
    `macroStateSeq` (the σ-general engine). -/
noncomputable def macroStateSeqσ (nba : NA.Buchi Q Symbol)
    [Fintype Q] (σ : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ℕ → MacroStateAt Q
  | 0 => ms0
  | n + 1 =>
    let prev := macroStateSeqσ nba σ ms0 w htrans n
    macroTransition nba prev (w n) σ (htrans n prev)

/-- `macroStateSeqσ (n + 1)` is obtained from `macroStateSeqσ n` via the
    σ-general `macroTransition`. -/
lemma macroStateSeqσ_succ (nba : NA.Buchi Q Symbol)
    [Fintype Q] (σ : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) :
    macroStateSeqσ nba σ ms0 w htrans (n + 1) =
    macroTransition nba (macroStateSeqσ nba σ ms0 w htrans n) (w n) σ
      (htrans n (macroStateSeqσ nba σ ms0 w htrans n)) := by
  simp only [macroStateSeqσ]


/-- **The rank pool equals the arity from step 1 on (σ-general):** for
    `i ≥ 1` the state is a `macroTransition` output whose pool is the
    transition slice's length. -/
lemma macroStateSeqσ_poolSize_eq_arity (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σ : MergeStrategy Q) (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi : 1 ≤ i) :
    (macroStateSeqσ nba σ ms0 w htrans i).comp.arity
      = (macroStateSeqσ nba σ ms0 w htrans i).poolSize := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [macroStateSeqσ_succ nba σ ms0 w htrans i']
  rfl

/-- **The rank pool is bounded by `|Q|` from step 1 on (σ-general):** the
    merge cannot grow the state space beyond the component bound. -/
lemma macroStateSeqσ_poolSize_le_card (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σ : MergeStrategy Q) (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi : 1 ≤ i) :
    (macroStateSeqσ nba σ ms0 w htrans i).poolSize ≤ Fintype.card Q := by
  have harity := macroStateSeqσ_poolSize_eq_arity nba σ ms0 w htrans i hi
  rw [← harity]
  exact Component.arity_le_card _

/-! ## Run-containment invariant (det:1432–1433)

The key invariant: at each step `i`, the run's current state `ρᵢ` is in the
union of sets of the macro-state `cᵢ` (i.e., `ρᵢ ∈ Q_{cᵢ}`).

**Base case (det:1428):** `ρ₀ ∈ nba.start = Q₀ ⊆ Q_{c₀}`.

**Inductive step:** if `q ∈ Q_t` and `Tr(q, wᵢ, q')`, then `q' ∈ Q_{t'}`.
Proof: `q' ∈ setImage(Q_t, wᵢ) = ∪_j reducedSucc(S_j)` (by
`reducedSucc_union_eq_image`). So `q'` is in some `reducedSucc(S_k)`,
hence in a left/right child of position `k` in the step output.
After prune (keeps non-empty children), merge (identity), normalize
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
      child set after `step`, then prune/normalize preserve membership. -/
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
/-- **The σ-general transition's `Q_t` is the union of the transition
    slice's sets** (the σ-general form of the identity bridge used by
    `run_containment`): the merge only groups sets (their union is kept by
    `mergeSlice_union`), so the successor component's tracked-state carrier
    is the merged-normalized slice's union. -/
lemma macroTransition_Q_t_eq (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length) :
    (macroTransition nba ms x σ hpos).comp.Q_t
      = ⋃ e ∈ transSliceM nba ms.comp x σ hpos, (e : PreEntry Q).s := by
  have hne : 0 < (prune (step nba ms.comp x)).slice.length := by
    have hlen := normalize_length (prune (step nba ms.comp x)).slice
    omega
  have h_key := preSliceToComponent_normalize_Q_t_eq
    (mergeSlice (prune (step nba ms.comp x)).slice
      (σ.choose (prune (step nba ms.comp x)).slice (prune (step nba ms.comp x)).domRank
        (prune (step nba ms.comp x)).green hne))
    (by rw [normalize_length, mergeSlice_length]; omega)
    (transSliceM_get_nonempty nba ms.comp x σ hpos)
    (by
      intro i j hij
      have hpair : (mergeSlice (prune (step nba ms.comp x)).slice
          (σ.choose (prune (step nba ms.comp x)).slice (prune (step nba ms.comp x)).domRank
            (prune (step nba ms.comp x)).green hne)).Pairwise
          (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
        mergeSlice_pairwise_disjoint _
          (prune_slice_pairwise_disjoint (step nba ms.comp x)
            (step_pairwise_disjoint nba ms.comp x))
      have hnpair : (normalize (mergeSlice (prune (step nba ms.comp x)).slice
          (σ.choose (prune (step nba ms.comp x)).slice (prune (step nba ms.comp x)).domRank
            (prune (step nba ms.comp x)).green hne))).Pairwise
          (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
        normalize_preserves_pairwise_s _ hpair
      by_cases hlt : i < j
      · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hnpair i j hlt
      · have hji : j < i := by omega
        exact Disjoint.symm
          ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hnpair j i hji))
  exact h_key


/-- **The σ-general run containment:** the tracked accepting run stays in the
    tracked-state set `Q_t` along the σ-general construction — the merge
    only groups sets (their union is preserved by `mergeSlice_union`), so
    the identity-pipeline argument transports verbatim. -/
theorem run_containmentσ
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∀ i, (acceptingRun nba w haccept) i ∈
        (macroStateSeqσ nba σs ms0 w htrans i).comp.Q_t := by
  intro i
  induction i with
  | zero => exact hinit
  | succ i' ih =>
    let ρ := acceptingRun nba w haccept
    let cσ := macroStateSeqσ nba σs ms0 w htrans
    have h_tr := acceptingRun_trans nba w haccept i'
    have h_qt := ih
    have h_img : ρ (i' + 1) ∈ nba.setImage (cσ i').comp.Q_t (w i') := by
      rw [LTS.mem_setImage]
      exact ⟨ρ i', h_qt, h_tr⟩
    have h_eq : (⋃ j : Fin (cσ i').comp.arity, reducedSucc nba (cσ i').comp j (w i'))
              = nba.setImage (cσ i').comp.Q_t (w i') :=
      reducedSucc_union_eq_image nba (cσ i').comp (w i')
    rw [← h_eq] at h_img
    simp only [Set.mem_iUnion] at h_img
    obtain ⟨k, hk_reduced⟩ := h_img
    have h_step : ρ (i' + 1) ∈ ⋃ e ∈ step nba (cσ i').comp (w i'), (e : PreEntry Q).s := by
      have h := step_covers_reducedSucc nba (cσ i').comp (w i')
      have h_in_A : ρ (i' + 1) ∈
          ⋃ k : Fin (cσ i').comp.arity, reducedSucc nba (cσ i').comp k (w i') := by
        simp only [Set.mem_iUnion]
        exact ⟨k, hk_reduced⟩
      exact h h_in_A
    have h_prune : ρ (i' + 1) ∈
        ⋃ e ∈ (prune (step nba (cσ i').comp (w i'))).slice, (e : PreEntry Q).s :=
      prune_preserves_union (step nba (cσ i').comp (w i')) h_step
    have hne : 0 < (prune (step nba (cσ i').comp (w i'))).slice.length := by
      have hlen := normalize_length (prune (step nba (cσ i').comp (w i'))).slice
      have := htrans i' (cσ i')
      omega
    have h_mg : ρ (i' + 1) ∈ ⋃ e ∈ mergeSlice (prune (step nba (cσ i').comp (w i'))).slice
        (σs.choose (prune (step nba (cσ i').comp (w i'))).slice
          (prune (step nba (cσ i').comp (w i'))).domRank
          (prune (step nba (cσ i').comp (w i'))).green hne), (e : PreEntry Q).s :=
      mergeSlice_union _ _ h_prune
    have h_norm : ρ (i' + 1) ∈ ⋃ e ∈ normalize (mergeSlice
        (prune (step nba (cσ i').comp (w i'))).slice
        (σs.choose (prune (step nba (cσ i').comp (w i'))).slice
          (prune (step nba (cσ i').comp (w i'))).domRank
          (prune (step nba (cσ i').comp (w i'))).green hne)), (e : PreEntry Q).s :=
      normalize_preserves_union _ _ h_mg
    have h_succ : macroStateSeqσ nba σs ms0 w htrans (i' + 1) =
        macroTransition nba (cσ i') (w i') σs (htrans i' (cσ i')) :=
      macroStateSeqσ_succ _ _ _ _ _ _
    rw [h_succ]
    rw [macroTransition_Q_t_eq nba (cσ i') (w i') σs (htrans i' (cσ i'))]
    exact h_norm


/-- **Tree-model `profileAtσ` (R5, σ-general):** the rank-profile of the
    tracked run-state at time `n` along the σ-general construction — the
    form the σ-general soundness theorem consumes. -/
noncomputable def profileAtσ
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σ : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) : List ℕ :=
  rankProfileOf (macroStateSeqσ nba σ ms0 w htrans n).comp
    (acceptingRun nba w haccept n)
    (run_containmentσ nba σ w haccept ms0 hinit htrans n)

/-- **hbounded is provable (σ-general):** the k-cut of `profileAtσ n` has
    length ≤ `k + 1` (strictly increasing profile) and all elements
    ≤ `max ms0.poolSize |Q|` (profile elements < poolSize; for n = 0 the
    pool is `ms0.poolSize`, for n ≥ 1 it is the arity ≤ |Q| via
    `macroStateSeqσ_poolSize_le_card`).  The σ mirror of
    `profileAt_hbounded` — the plumbing through `idxOf`/`rankProfileOf` is
    engine-agnostic; the run-state position comes from
    `run_containmentσ`. -/
lemma profileAt_hboundedσ
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) :
    ∃ bound : ℕ, ∀ i, (kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i)).length ≤ bound ∧
      ∀ r ∈ kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i), r ≤ bound + k := by
  -- For n ≥ 1: poolSize = arity ≤ |Q| (macroStateSeqσ_poolSize_le_card)
  -- For n = 0: poolSize = ms0.poolSize (might be larger, use as bound)
  -- Length: always ≤ k+1 (strictly increasing profile)
  set card := Fintype.card Q
  set bound := max (k + 1) (max ms0.poolSize card)
  refine ⟨bound, ?_⟩
  intro i
  let c := (macroStateSeqσ nba σs ms0 w htrans i).comp
  let pool := (macroStateSeqσ nba σs ms0 w htrans i).poolSize
  let ρ := acceptingRun nba w haccept
  have h_rc : ρ i ∈ c.Q_t := run_containmentσ nba σs w haccept ms0 hinit htrans i
  have h_pos : ∃ pos : Fin c.arity, c.idxOf (ρ i) = some pos ∧ ρ i ∈ c.sets pos := by
    rw [Component.Q_t, Set.mem_iUnion] at h_rc
    obtain ⟨pos, hpos⟩ := h_rc
    refine ⟨pos, ?_, hpos⟩
    have h_ex : ∃ j : Fin c.arity, ρ i ∈ c.sets j := ⟨pos, hpos⟩
    have h_choose_eq : Classical.choose h_ex = pos := by
      apply c.idxOf_unique
      · exact Classical.choose_spec h_ex
      · exact hpos
    rw [Component.idxOf, dite_eq_left h_ex, h_choose_eq]
  obtain ⟨pos, h_idxOf, h_pos_mem⟩ := h_pos
  have h_profile : profileAtσ nba σs w haccept ms0 hinit htrans i = rankProfile c pos := by
    change rankProfileOf c (ρ i) h_rc = rankProfile c pos
    rw [rankProfileOf, h_idxOf]
  -- Element bound
  have h_elem : ∀ r ∈ kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i), r ≤ bound + k := by
    intro r hr
    have h_mem : r ∈ rankProfile c pos := by
      rw [← h_profile]; exact kcut_elements_mem r hr
    have h_lt : r < pool := rankProfile_elements_lt_poolSize c pos r h_mem
    -- pool ≤ max ms0.poolSize card: for n=0, pool=ms0.poolSize; for n≥1, pool=arity≤card
    have h_pool_le : pool ≤ max ms0.poolSize card := by
      by_cases hi : i = 0
      · -- n = 0: pool = ms0.poolSize
        change (macroStateSeqσ nba σs ms0 w htrans i).poolSize ≤ max ms0.poolSize card
        rw [hi]
        show (macroStateSeqσ nba σs ms0 w htrans 0).poolSize ≤ max ms0.poolSize card
        rw [show macroStateSeqσ nba σs ms0 w htrans 0 = ms0 from rfl]
        omega
      · -- n ≥ 1: pool = arity ≤ card
        have har := macroStateSeqσ_poolSize_le_card nba σs ms0 w htrans i (by omega)
        omega
    omega
  -- Length bound
  have h_pw := rankProfile_strictly_increasing c pos
  have h_len : (kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i)).length ≤ bound := by
    rw [h_profile]; exact (kcut_length_le_of_pairwise_lt h_pw).trans (Nat.le_max_left _ _)
  exact ⟨h_len, h_elem⟩

lemma soundness_conclusion
    (priority : ℕ → ℕ) -- priority sequence of the DPA run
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

/-- **C1 (tree-model, σ-general):** the accepting run visits left children
    infinitely often along the σ-general sequence.  Mirror of
    `accepting_run_visits_leftChild_inf_tree` with `macroStateSeqσ` and
    `run_containmentσ`. -/
lemma accepting_run_visits_leftChild_inf_treeσ
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∃ᶠ i in Filter.atTop,
      ∃ j : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity,
        (acceptingRun nba w haccept) (i + 1) ∈
          leftChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp j (w i) := by
  let ρ := acceptingRun nba w haccept
  let c := macroStateSeqσ nba σs ms0 w htrans
  have h_inf_accept := acceptingRun_inf_accept nba w haccept
  have h_inf_accept_succ : ∃ᶠ i in Filter.atTop, ρ (i + 1) ∈ nba.accept := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk_ge, hk_acc⟩ := (Filter.frequently_atTop.mp h_inf_accept) (N + 1)
    refine ⟨k - 1, ?_, ?_⟩
    · omega
    · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      rw [hk1]; exact hk_acc
  have h_rc := run_containmentσ nba σs w haccept ms0 hinit htrans
  refine h_inf_accept_succ.mono ?_
  intro i hi_accept
  have h_tr := acceptingRun_trans nba w haccept i
  have h_img : ρ (i + 1) ∈ nba.setImage (c i).comp.Q_t (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rc i, h_tr⟩
  exact accepting_successor_in_some_leftChild nba (c i).comp (w i)
    (ρ (i + 1)) hi_accept h_img


end LeanNbadet.Determinize.Soundness
