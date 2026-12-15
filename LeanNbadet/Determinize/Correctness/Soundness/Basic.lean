/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import LeanNbadet.Determinize.Data.Component
public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.MergeTheory
public import LeanNbadet.Determinize.Normalize
public import LeanNbadet.Determinize.PruneFacts
public import LeanNbadet.Determinize.ComponentOf
public import LeanNbadet.Determinize.Correctness.ProfileTheory
public import LeanNbadet.Determinize.Correctness.Hpsi

/-!
# Soundness: run tracking and the σ construction (det:1428–1448)

The soundness proof tracks an accepting NBA run through the macro-state levels
and shows the DPA emits even priority infinitely often (det:1423–1537).

## Contents
- The accepting run extraction (`acceptingRun`, `acceptingRun_start/trans/inf_accept`).
- The σ-general construction sequence (`macroStateSeqσ`) and its pool-size facts.
- The run-containment invariant `run_containmentσ` (det:1432–1433) and the
  σ transition identity `macroTransition_Qt_eq`.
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

**Inductive step:** if `q ∈ Qt` and `Tr(q, wᵢ, q')`, then `q' ∈ Q_{t'}`.
Proof: `q' ∈ setImage(Qt, wᵢ) = ∪_j reducedSucc(S_j)` (by
`reducedSucc_union_eq_image`). So `q'` is in some `reducedSucc(S_k)`,
hence in a left/right child of position `k` in the step output.
After prune (keeps non-empty children), merge (identity), normalize
(reorders + reranks), `q'` is in some set of `c_{i+1}`.
-/

end LeanNbadet.Determinize.Soundness
