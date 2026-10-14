/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E2
public import LeanNbadet.Determinize.Correctness.Completeness.E2Transition

/-!
# completeness E2 — the σ-general interval layer

The σ-general mirror of E2's `good(i)`/`Regime` layer: the pipeline is
`pipeSeqσ` at an arbitrary merge strategy.  All rank-source lemmas it uses
(`slice_rank_source_span`, `prune_slice_pos_eq_of_set_eq`, ...) are already
component-generic and live in `E2`.

## Contents
- `pipeSeqσ_succ`, `pipeSeqσ_comp_succ`, `msComponentTransition_rank_surjectiveσ`.
- `rank_existsσ`, `rankIdxσ`, `rankIdx_specσ`.
- `BadFromσ`, `goodLeftσ`, `goodSetσ` and their laws.
- `Regimeσ` (the transition regime).
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- One σ pipeline step at the macro-state level. -/
lemma pipeSeqσ_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ) :
    pipeSeqσ nba σs hne htotal w (i + 1)
      = macroTransition nba (pipeSeqσ nba σs hne htotal w i) (w i) σs
          (htrans_of_total nba htotal w i (pipeSeqσ nba σs hne htotal w i)) := by
  change macroStateSeqσ nba σs (initialMacroState nba hne) w
      (htrans_of_total nba htotal w) (i + 1)
    = macroTransition nba (macroStateSeqσ nba σs (initialMacroState nba hne) w
        (htrans_of_total nba htotal w) i)
        (w i) σs
        (htrans_of_total nba htotal w i (macroStateSeqσ nba σs
          (initialMacroState nba hne) w (htrans_of_total nba htotal w) i))
  rw [macroStateSeqσ_succ]

/-- The component of the `(i+1)`-th σ macro state is the
    `msComponentTransition` output. -/
lemma pipeSeqσ_comp_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ) :
    (pipeSeqσ nba σs hne htotal w (i + 1)).comp
      = msComponentTransition nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)
          σs
          (htrans_of_total nba htotal w i ((pipeSeqσ nba σs hne htotal w i))) := by
  cases pipeSeqσ_succ nba σs hne htotal w i
  rfl

/-- Rank surjectivity for `msComponentTransition` outputs (the σ-general
    macro-state transitions): dense ranks hit every value below the arity. -/
lemma msComponentTransition_rank_surjectiveσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    {k : ℕ} (hk : k < (msComponentTransition nba c x σs hpos).arity) :
    ∃ j : Fin (msComponentTransition nba c x σs hpos).arity,
      ((msComponentTransition nba c x σs hpos).rank j : ℕ) = k := by
  unfold msComponentTransition preSliceToComponentNormalize preSliceToComponent
  exact preSliceToComponentNormalize_rank_surjective _ _ _ _ hk

/-- **The rank-`k` set exists at time `i ≥ 1` whenever `k` is below the
    arity** (σ-general). -/
lemma rank_existsσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {i k : ℕ} (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) :
    ∃ j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity,
      ((pipeSeqσ nba σs hne htotal w i).comp.rank j : ℕ) = k := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [pipeSeqσ_comp_succ nba σs hne htotal w i']
  exact msComponentTransition_rank_surjectiveσ nba ((pipeSeqσ nba σs hne htotal w i').comp)
    (w i') σs _ hk

/-- The index of the rank-`k` set at time `i` (σ-general). -/
noncomputable def rankIdxσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) :
    Fin (pipeSeqσ nba σs hne htotal w i).comp.arity :=
  Classical.choose (rank_existsσ nba σs hne htotal w hi hk)

lemma rankIdx_specσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) :
    ((pipeSeqσ nba σs hne htotal w i).comp.rank
      (rankIdxσ nba σs hne htotal w k i hi hk) : ℕ) = k :=
  Classical.choose_spec (rank_existsσ nba σs hne htotal w hi hk)

/-- An infinite unmarked run-DAG path starting at `(i, j)` (σ-general). -/
def BadFromσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i j : ℕ) : Prop :=
  ∃ (p : ℕ → ℕ) (hp : ∀ t, p t < (pipeSeqσ nba σs hne htotal w (i + t)).comp.arity),
    p 0 = j
    ∧ (∀ t, dagEdgeσ nba σs hne htotal w (i + t)
        ⟨p t, hp t⟩ ⟨p (t + 1), hp (t + 1)⟩)
    ∧ (∀ t, ¬ dagMarkedσ nba σs hne htotal w (i + t)
        ⟨p t, hp t⟩ ⟨p (t + 1), hp (t + 1)⟩)

/-- The candidate set for the bad left neighbour (σ-general). -/
noncomputable def goodLeftCandσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) : Finset ℕ :=
  (Finset.range ((rankIdxσ nba σs hne htotal w k i hi hk : Fin _) : ℕ)).filter
    (fun j => BadFromσ nba σs hne htotal w i j)

/-- The bad left neighbour `l_i` (σ-general). -/
noncomputable def goodLeftσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) : Option ℕ :=
  if h : (goodLeftCandσ nba σs hne htotal w k i hi hk).Nonempty then
    some ((goodLeftCandσ nba σs hne htotal w k i hi hk).max' h)
  else none

lemma goodLeft_specσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) {l : ℕ}
    (hl : goodLeftσ nba σs hne htotal w k i hi hk = some l) :
    (goodLeftCandσ nba σs hne htotal w k i hi hk).Nonempty
    ∧ l ∈ goodLeftCandσ nba σs hne htotal w k i hi hk
    ∧ ∀ j ∈ goodLeftCandσ nba σs hne htotal w k i hi hk, j ≤ l := by
  unfold goodLeftσ at hl
  split at hl
  · rename_i h
    rw [Option.some.injEq] at hl
    subst hl
    exact ⟨h, Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
  · exact absurd hl (by simp)

lemma goodLeft_mem_boundsσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) {l j : ℕ}
    (hl : goodLeftσ nba σs hne htotal w k i hi hk = some l)
    (hj : j ∈ goodLeftCandσ nba σs hne htotal w k i hi hk) :
    j ≤ l :=
  (goodLeft_specσ nba σs hne htotal w k i hi hk hl).2.2 j hj

lemma goodLeft_ltσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) {l : ℕ}
    (hl : goodLeftσ nba σs hne htotal w k i hi hk = some l) :
    l < (rankIdxσ nba σs hne htotal w k i hi hk : Fin _) := by
  have hmem := (goodLeft_specσ nba σs hne htotal w k i hi hk hl).2.1
  rw [goodLeftCandσ, Finset.mem_filter, Finset.mem_range] at hmem
  exact hmem.1

lemma goodLeft_badσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) {l : ℕ}
    (hl : goodLeftσ nba σs hne htotal w k i hi hk = some l) :
    BadFromσ nba σs hne htotal w i l := by
  have hmem := (goodLeft_specσ nba σs hne htotal w k i hi hk hl).2.1
  rw [goodLeftCandσ, Finset.mem_filter] at hmem
  exact hmem.2

lemma goodLeft_none_iffσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) :
    goodLeftσ nba σs hne htotal w k i hi hk = none
      ↔ goodLeftCandσ nba σs hne htotal w k i hi hk = ∅ := by
  unfold goodLeftσ
  by_cases h : (goodLeftCandσ nba σs hne htotal w k i hi hk).Nonempty
  · rw [dite_eq_left h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd h (by simp [hc])⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp h, fun _ => rfl⟩

/-- `good(i)` (σ-general): the union of the sets from just right of the bad
    left neighbour up to the rank-k set. -/
def goodSetσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) : Set Q :=
  {q | ∃ j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity,
      (∀ l, goodLeftσ nba σs hne htotal w k i hi hk = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (rankIdxσ nba σs hne htotal w k i hi hk : Fin _)
      ∧ q ∈ (pipeSeqσ nba σs hne htotal w i).comp.sets j}

/-- (a) `good(i)` is nonempty — it contains the rank-k set (σ-general). -/
lemma goodSet_nonemptyσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) :
    (goodSetσ nba σs hne htotal w k i hi hk).Nonempty := by
  obtain ⟨q, hq⟩ := ((pipeSeqσ nba σs hne htotal w i).comp).nonempty
    (rankIdxσ nba σs hne htotal w k i hi hk)
  refine ⟨q, rankIdxσ nba σs hne htotal w k i hi hk, ?_, le_rfl, hq⟩
  intro l hl
  exact goodLeft_ltσ nba σs hne htotal w k i hi hk hl

/-- **The rank-`k` right child is in the step pre-slice** (σ-general). -/
lemma rightChild_k_mem_stepσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) :
    (⟨rightChild nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (rankIdxσ nba σs hne htotal w k i hi hklt) (w i), k⟩ : PreEntry Q)
      ∈ step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i) := by
  have hb : 2 * ((rankIdxσ nba σs hne htotal w k i hi hklt : Fin _) : ℕ) + 1
      < (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)).length := by
    rw [step_length]
    have := (rankIdxσ nba σs hne htotal w k i hi hklt).isLt
    omega
  have hentry : (⟨rightChild nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (rankIdxσ nba σs hne htotal w k i hi hklt) (w i), k⟩ : PreEntry Q)
      = (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))[
          2 * ((rankIdxσ nba σs hne htotal w k i hi hklt : Fin _) : ℕ) + 1]'hb := by
    rw [step_entry_rightChild nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)
      (rankIdxσ nba σs hne htotal w k i hi hklt) hb]
    exact congrArg (fun r => (⟨rightChild nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (rankIdxσ nba σs hne htotal w k i hi hklt) (w i), r⟩ : PreEntry Q))
      (rankIdx_specσ nba σs hne htotal w k i hi hklt).symm
  rw [hentry]
  exact List.getElem_mem hb

/-- `k` occurs among the step's ranks (σ-general). -/
lemma k_mem_imgAlphaHatσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) :
    k ∈ (pruneWalk (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))
      none [] ⟨[], [], []⟩).imgAlphaHat :=
  imgAlphaHat_mem_of_mem _ _ (rightChild_k_mem_stepσ nba σs hne htotal w hi hklt)

/-- `k` survives the prune whenever it is not red (σ-general). -/
lemma k_mem_prunedσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).red) :
    ∃ e ∈ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice,
      e.r = k := by
  by_contra hcon
  apply hnred
  simp only [prune] at hcon ⊢
  rw [Set.mem_ofPred_eq, List.mem_filter]
  refine ⟨k_mem_imgAlphaHatσ nba σs hne htotal w hi hklt, ?_⟩
  rw [decide_eq_true_iff]
  intro hmemT
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmemT
  exact hcon (by
    have : e ∈ (pruneWalk (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))
        none [] ⟨[], [], []⟩).sliceRev.reverse := he
    exact ⟨e, this, her⟩)

/-- The pruned position of the rank-`k` entry exists (σ-general). -/
lemma kSlot_existsσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).red) :
    ∃ p : Fin ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (w i))).slice).length,
      ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.get p).r
        = k := by
  obtain ⟨e, he, her⟩ := k_mem_prunedσ nba σs hne htotal w hi hklt hnred
  obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp he
  refine ⟨⟨p, hp⟩, ?_⟩
  rw [List.get_eq_getElem, hpe]
  exact her

/-- The pruned position of the rank-`k` set (σ-general). -/
noncomputable def kSlotσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).red) :
    Fin ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice).length :=
  Classical.choose (kSlot_existsσ nba σs hne htotal w hi hklt hnred)

lemma kSlot_specσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).red) :
    ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.get
      (kSlotσ nba σs hne htotal w hi hklt hnred)).r = k :=
  Classical.choose_spec (kSlot_existsσ nba σs hne htotal w hi hklt hnred)

/-- **The left subtree boundary of the rank-`k` set has rank `< k`**
    (σ-general). -/
lemma leftBound_specσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity)
    {j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity}
    (hj : (pipeSeqσ nba σs hne htotal w i).comp.leftBound
      (rankIdxσ nba σs hne htotal w k i hi hklt) = some j) :
    (j : ℕ) < (rankIdxσ nba σs hne htotal w k i hi hklt : Fin _) ∧
    (pipeSeqσ nba σs hne htotal w i).comp.rank j ≤
      (pipeSeqσ nba σs hne htotal w i).comp.rank
        (rankIdxσ nba σs hne htotal w k i hi hklt) ∧
    ∀ k' : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity,
      (j : ℕ) < (k' : ℕ) →
      (k' : ℕ) < (rankIdxσ nba σs hne htotal w k i hi hklt : Fin _) →
      (pipeSeqσ nba σs hne htotal w i).comp.rank
        (rankIdxσ nba σs hne htotal w k i hi hklt) <
        (pipeSeqσ nba σs hne htotal w i).comp.rank k' := by
  unfold RankTuple.leftBound at hj
  by_cases h : ∃ j' : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity,
      (j' : ℕ) < (rankIdxσ nba σs hne htotal w k i hi hklt : Fin _) ∧
      (pipeSeqσ nba σs hne htotal w i).comp.rank j' ≤
        (pipeSeqσ nba σs hne htotal w i).comp.rank
          (rankIdxσ nba σs hne htotal w k i hi hklt) ∧
      ∀ k' : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity,
        (j' : ℕ) < (k' : ℕ) →
        (k' : ℕ) < (rankIdxσ nba σs hne htotal w k i hi hklt : Fin _) →
        (pipeSeqσ nba σs hne htotal w i).comp.rank
          (rankIdxσ nba σs hne htotal w k i hi hklt) <
          (pipeSeqσ nba σs hne htotal w i).comp.rank k'
  · rw [dite_eq_left h] at hj
    rw [Option.some.injEq] at hj
    obtain hspec := h.choose_spec
    rwa [show h.choose = j from hj] at hspec
  · rw [dite_eq_right h] at hj
    simp at hj

lemma leftBound_rank_ltσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity)
    {j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity}
    (hj : (pipeSeqσ nba σs hne htotal w i).comp.leftBound
      (rankIdxσ nba σs hne htotal w k i hi hklt) = some j) :
    ((pipeSeqσ nba σs hne htotal w i).comp.rank j : ℕ) < k := by
  obtain ⟨hjlt, hjrle, -⟩ := leftBound_specσ nba σs hne htotal w hi hklt hj
  have hle : (((pipeSeqσ nba σs hne htotal w i).comp.rank j : Fin _) : ℕ)
      ≤ ((pipeSeqσ nba σs hne htotal w i).comp.rank
          (rankIdxσ nba σs hne htotal w k i hi hklt) : ℕ) :=
    Fin.le_def.mp hjrle
  rw [rankIdx_specσ nba σs hne htotal w k i hi hklt] at hle
  by_contra hcon
  push Not at hcon
  have hval : (((pipeSeqσ nba σs hne htotal w i).comp.rank j : Fin _) : ℕ) = k :=
    le_antisymm hle hcon
  have hjeq : j = rankIdxσ nba σs hne htotal w k i hi hklt :=
    ((pipeSeqσ nba σs hne htotal w i).comp).rank_injective
      (Fin.ext (hval.trans (rankIdx_specσ nba σs hne htotal w k i hi hklt).symm))
  exact absurd hjeq (ne_of_lt hjlt)

/-- **E2 — the σ-general transition regime.** -/
structure Regimeσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i₀ : ℕ) : Prop where
  hi₀ : 1 ≤ i₀
  hlt : ∀ i ≥ i₀, k < (pipeSeqσ nba σs hne htotal w i).comp.arity
  hk_card : k < Fintype.card Q
  hno_small : ∀ i ≥ i₀, ∀ r, r < k →
    r ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).green
      ∪ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).red
  hk_nred : ∀ i ≥ i₀,
    k ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).red
  hgreen : ∃ᶠ i in atTop,
    k ∈ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).green

/-- **Density below `k` from a count lower bound:** a nodup rank list with at
    least `k` entries of rank `< k` contains every value below `k`. -/
lemma all_below_of_count {ps : PreSlice Q} {k : ℕ}
    (hnod : (ps.map (·.r)).Nodup)
    (hfloor : k ≤ (ps.filter (fun e : PreEntry Q => e.r < k)).length) :
    ∀ v, v < k → ∃ (l : ℕ) (hl : l < ps.length), (ps[l]'hl).r = v := by
  have hnodf : ((ps.filter (fun e : PreEntry Q => e.r < k)).map (·.r)).Nodup :=
    hnod.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      (List.filter_sublist (p := fun x : PreEntry Q => decide (x.r < k)) (l := ps)))
  have hsub : ((ps.filter (fun e : PreEntry Q => e.r < k)).map (·.r)).toFinset
      ⊆ Finset.range k := by
    intro x hx
    rw [Finset.mem_range]
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    rw [List.mem_filter] at he
    exact decide_eq_true_iff.mp he.2
  have hcap : (ps.filter (fun e : PreEntry Q => e.r < k)).length ≤ k := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hnodf, List.length_map] at h1
    exact h1
  have hlen : (ps.filter (fun e : PreEntry Q => e.r < k)).length = k :=
    le_antisymm hcap hfloor
  have hcard_eq : ((ps.filter (fun e : PreEntry Q => e.r < k)).map (·.r)).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup hnodf, List.length_map, hlen]
  have hrange : Finset.range k ⊆ ((ps.filter (fun e : PreEntry Q => e.r < k)).map
      (·.r)).toFinset := by
    intro x hx
    by_contra hcon
    have hsub' : ((ps.filter (fun e : PreEntry Q => e.r < k)).map (·.r)).toFinset ∪ {x}
        ⊆ Finset.range k := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy' | hy'
      · exact hsub hy'
      · rw [Finset.mem_singleton] at hy'
        subst hy'
        exact hx
    have h1 := Finset.card_le_card hsub'
    have h2 : (((ps.filter (fun e : PreEntry Q => e.r < k)).map (·.r)).toFinset ∪ {x}).card
        = k + 1 := by
      rw [Finset.card_union_of_disjoint]
      · rw [hcard_eq, Finset.card_singleton]
      · rw [Finset.disjoint_singleton_right]
        exact hcon
    rw [h2, Finset.card_range] at h1
    omega
  intro v hv
  have hvmem : v ∈ ((ps.filter (fun e : PreEntry Q => e.r < k)).map (·.r)).toFinset :=
    hrange (Finset.mem_range.mpr hv)
  obtain ⟨e, he_f, her⟩ := List.mem_map.mp (List.mem_toFinset.mp hvmem)
  have he_ps : e ∈ ps := (List.mem_filter.mp he_f).1
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he_ps
  exact ⟨l, hl, by rw [hle]; exact her⟩

/-- **Every value `v < k` occurs as a pruned rank at `i ≥ i₀`** (σ-general
    frozen-count extraction). -/
lemma frozen_all_belowσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ i : ℕ}
    (R : Regimeσ nba σs hne htotal w k i₀) (hi : i₀ ≤ i) {v : ℕ} (hv : v < k) :
    ∃ (l : ℕ) (hl : l < (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (w i))).slice.length),
      ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.get
        ⟨l, hl⟩).r = v := by
  have hi1 : 1 ≤ i := le_trans R.hi₀ hi
  set sl : PreSlice Q := (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice
    with hsl
  have hnod : (sl.map (·.r)).Nodup := by
    rw [hsl]
    exact prune_ranks_nodup _ (step_ranks_nodup_gen nba _ (w i))
  have hnodf : ((sl.filter (·.r < k)).map (·.r)).Nodup :=
    hnod.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      (List.filter_sublist (p := fun x : PreEntry Q => decide (x.r < k)) (l := sl)))
  have hfloor : k ≤ (sl.filter (·.r < k)).length := by
    have hdom : k ≤ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).domRank :=
      le_domRank_of_not_active_below _
        (R.hno_small i hi) (by have := R.hk_card; omega)
    have har : k ≤ (macroStateSeqσ nba σs (initialMacroState nba hne)
        w (htrans_of_total nba htotal w) i).comp.arity := by
      have h := R.hlt i hi
      change k < (macroStateSeqσ nba σs (initialMacroState nba hne)
        w (htrans_of_total nba htotal w) i).comp.arity at h
      omega
    have hthis := frozen_of_arity_geσ nba σs (initialMacroState nba hne)
      w (htrans_of_total nba htotal w) k i hi1 hdom har
    rw [show (prune (step nba (macroStateSeqσ nba σs
        (initialMacroState nba hne) w (htrans_of_total nba htotal w) i).comp
        (w i))).slice = sl from by rw [hsl]; rfl] at hthis
    exact hthis
  have hcap : (sl.filter (·.r < k)).length ≤ k := by
    have hcard : ((sl.filter (·.r < k)).map (·.r)).toFinset.card ≤ k := by
      have hsub : ((sl.filter (·.r < k)).map (·.r)).toFinset ⊆ Finset.range k := by
        intro x hx
        rw [Finset.mem_range]
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        rw [List.mem_filter] at he
        exact decide_eq_true_iff.mp he.2
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_range] at h1
    rw [List.toFinset_card_of_nodup hnodf, List.length_map] at hcard
    exact hcard
  have hlen : (sl.filter (·.r < k)).length = k := le_antisymm hcap hfloor
  have hrange : Finset.range k ⊆ ((sl.filter (·.r < k)).map (·.r)).toFinset := by
    intro x hx
    by_contra hcon
    have hsub : ((sl.filter (·.r < k)).map (·.r)).toFinset ⊆ (Finset.range k).erase x := by
      intro y hy
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hyx
        exact hcon (hyx ▸ hy)
      · rw [Finset.mem_range]
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        rw [List.mem_filter] at he
        exact decide_eq_true_iff.mp he.2
    have hcard2 : ((sl.filter (·.r < k)).map (·.r)).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup hnodf, List.length_map, hlen]
    have h1 := Finset.card_le_card hsub
    rw [hcard2, Finset.card_erase_of_mem hx, Finset.card_range] at h1
    omega
  have hvmem : v ∈ ((sl.filter (·.r < k)).map (·.r)).toFinset :=
    hrange (Finset.mem_range.mpr hv)
  obtain ⟨e, he, her⟩ := List.mem_map.mp (List.mem_toFinset.mp hvmem)
  rw [List.mem_filter] at he
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he.1
  refine ⟨l, ?_, ?_⟩
  · rw [hsl]
    exact hl
  · change (sl.get ⟨l, hl⟩).r = v
    rw [List.get_eq_getElem, hle]
    exact her

/-- The merge spec of the σ-transition at `(c, x)`. -/
noncomputable def pipeSpecσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank :=
  σs.choose (prune (step nba c x)).slice
    (prune (step nba c x)).domRank (prune (step nba c x)).green
    (by have hlen := normalize_length (prune (step nba c x)).slice; omega)

/-- The arity of the next σ component is the merged slice's length. -/
lemma msComponentTransition_arity_eqσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    (msComponentTransition nba c x σs hpos).arity
      = (mergeSlice (prune (step nba c x)).slice (pipeSpecσ nba σs c x hpos)).length := by
  unfold msComponentTransition preSliceToComponentNormalize preSliceToComponent
  change (normalize (mergeSlice (prune (step nba c x)).slice _)).length
    = (mergeSlice (prune (step nba c x)).slice (pipeSpecσ nba σs c x hpos)).length
  rw [normalize_length, mergeSlice_length, mergeSlice_length]
  rfl

/-- **A merged group's state lies in the next σ component's set.** -/
lemma nextComp_sets_memσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (j : Fin ((pipeSpecσ nba σs c x hpos).grpMax + 1))
    (hj : (j : ℕ) < (msComponentTransition nba c x σs hpos).arity)
    {q : Q}
    (hq : q ∈ (mergedEntry (prune (step nba c x)).slice
      (pipeSpecσ nba σs c x hpos) j).s) :
    q ∈ (msComponentTransition nba c x σs hpos).sets ⟨j, hj⟩ := by
  have hj' : (j : ℕ)
      < (normalize (mergeSlice (prune (step nba c x)).slice
          (pipeSpecσ nba σs c x hpos))).length := by
    rw [normalize_length, ← msComponentTransition_arity_eqσ nba σs c x hpos]
    exact hj
  have h1 : q ∈ ((normalize (mergeSlice (prune (step nba c x)).slice
      (pipeSpecσ nba σs c x hpos))).get ⟨(j : ℕ), hj'⟩).s := by
    simp only [normalize]
    rw [List.get_eq_getElem, List.getElem_mapIdx, mergeSlice_getElem]
    exact hq
  exact h1

/-- **The next σ component's rank is the merged rank.** -/
lemma nextComp_rank_eqσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (j : Fin ((pipeSpecσ nba σs c x hpos).grpMax + 1))
    (hj : (j : ℕ) < (msComponentTransition nba c x σs hpos).arity) :
    (((msComponentTransition nba c x σs hpos).rank ⟨j, hj⟩ : Fin _) : ℕ)
      = ((normalize (mergeSlice (prune (step nba c x)).slice
          (pipeSpecσ nba σs c x hpos))).get
          ⟨(j : ℕ), by
            rw [normalize_length, ← msComponentTransition_arity_eqσ nba σs c x hpos]
            exact hj⟩).r := rfl

lemma target_pos_eq_grp_countσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {t : ℕ}
    {pE : ℕ} (hpE : pE < (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).length)
    {q : Q} (hqE : q ∈ ((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))[pE]'hpE).s)
    (j' : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeqσ nba σs hne htotal w (t + 1)).comp.sets j') :
    ∃ (u : ℕ)
        (hu : u < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length),
      u = (((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).take pE).filter
            (fun e : PreEntry Q => e.s.Nonempty)).length
      ∧ (j' : ℕ) = ((pipeSpecσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
            (htrans_of_total nba htotal w t ((pipeSeqσ nba σs hne htotal w t)))).grp ⟨u, hu⟩ : ℕ) :=
                by
  have hposN : 0 < (normalize (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeqσ nba σs hne htotal w t))
  obtain ⟨u, hu, huset, hucount⟩ :=
    prune_slice_getElem_of_nonempty (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))
      pE hpE ⟨q, hqE⟩
  let sp := pipeSpecσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t) hposN
  have hqmem : q ∈ (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).get
      ⟨u, hu⟩).s := by
    rw [List.get_eq_getElem, huset]
    exact hqE
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩).s :=
    mem_mergedEntry_of_mem sp hqmem
  have hgE_lt : (sp.grp ⟨u, hu⟩)
      < (msComponentTransition nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
          (σs) hposN).arity := by
    rw [msComponentTransition_arity_eqσ, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨u, hu⟩)
  have hq_comp : q ∈ (pipeSeqσ nba σs hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity) :=
    nextComp_sets_memσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩ hgE_lt hq_merged
  have hj'_eq : j' = (⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ :
      Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity) := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      (((pipeSeqσ nba σs hne htotal w (t + 1)).comp).disjoint j' _ hne') hqj') hq_comp
  exact ⟨u, hu, hucount, by rw [hj'_eq]⟩

/-- **The next level's rank-`k` position is the k-slot's merged group**: the
    dense normalized rank of the k-group is `k` (the frozen count), and ranks
    are injective. -/
lemma rankIdx_succ_eq_grp_kSlotσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regimeσ nba σs hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t) :
    ((rankIdxσ nba σs hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) : Fin _) : ℕ)
      = ((pipeSpecσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
            (htrans_of_total nba htotal w t ((pipeSeqσ nba σs hne htotal w t)))).grp
          (kSlotσ nba σs hne htotal w (le_trans R.hi₀ ht) (R.hlt t ht) (R.hk_nred t ht)) : ℕ) := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeqσ nba σs hne htotal w t))
  let sp := pipeSpecσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t) hposN
  set kS : Fin ((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).length :=
    kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) with hkS
  have hslot : (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).get kS).r =
      k :=
    kSlot_specσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hk_le : k ≤ (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length),
      (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).get ⟨l, hl⟩).r = v
          :=
    fun v hv => frozen_all_belowσ nba σs hne htotal w R ht hv
  have hgk_rank : (mergedEntry
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp kS, mergeSlotOf_lt_grpMax sp kS⟩).r = k :=
    mergedEntry_rank_eq_of_member sp hk_le kS hslot
  have hcount_eq : ((mergeSlice
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp).filter
        (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq sp hk_le hdist h_all
  have h_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup sp hdist)
  have hgK_lt : (sp.grp kS)
      < (msComponentTransition nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
          (σs) hposN).arity := by
    rw [msComponentTransition_arity_eqσ, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax kS)
  have hcomp_rankM : (((msComponentTransition nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
      (σs) hposN).rank
      ⟨sp.grp kS, hgK_lt⟩ : Fin _) : ℕ) = k := by
    refine (nextComp_rank_eqσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t) hposN
      ⟨sp.grp kS, mergeSlotOf_lt_grpMax sp kS⟩ hgK_lt).trans ?_
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp kS) (by
          rw [mergeSlice_length]
          exact Nat.lt_succ_of_le (sp.grp_le_grpMax kS))]
    rw [mergeSlice_getElem (j := ⟨sp.grp kS, mergeSlotOf_lt_grpMax sp kS⟩) (hj := _)]
    rw [hgk_rank]
    exact hcount_eq
  have hcomp_rank : (((pipeSeqσ nba σs hne htotal w (t + 1)).comp.rank
      (⟨sp.grp kS, hgK_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity)) : ℕ) = k :=
    hcomp_rankM
  have hri_eq : (rankIdxσ nba σs hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) : Fin _)
      = (⟨sp.grp kS, hgK_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity) :=
    (((pipeSeqσ nba σs hne htotal w (t + 1)).comp).rank_injective
      (Fin.ext ((rankIdx_specσ nba σs hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega))).trans hcomp_rank.symm)))
  exact congrArg Fin.val hri_eq

/-- **The core of the right-side no-entry:** a state in a pre-entry strictly
    right of the rank-`k` child, surviving strictly right of the k-slot,
    reaches a next-level position strictly right of the rank-`k` set.  The
    argument: its group is strictly right of the k-group (C2 / C1), the
    k-group is the rank-`k` set at the next level, and target sets are
    disjoint. -/
lemma right_coreσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regimeσ nba σs hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {pE : ℕ} (hpE : pE < (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).length)
    {q : Q} (hqE : q ∈ ((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))[pE]'hpE).s)
    (hlt_count : (kSlotσ nba σs hne htotal w (le_trans R.hi₀ ht) (R.hlt t ht)
        (R.hk_nred t ht) : Fin _)
      < (((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).take pE).filter
          (fun e : PreEntry Q => e.s.Nonempty)).length)
    (j' : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeqσ nba σs hne htotal w (t + 1)).comp.sets j') :
    (rankIdxσ nba σs hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) : Fin _) < j' :=
        by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeqσ nba σs hne htotal w t))
  -- the surviving member at the take-count of `pE`
  obtain ⟨u, hu, huset, hucount⟩ :=
    prune_slice_getElem_of_nonempty (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))
      pE hpE ⟨q, hqE⟩
  have hkSl_lt : (kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length :=
    (kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).get
      ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_specσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hklt_u : (kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _) < u :=
    hucount ▸ hlt_count
  -- the transition spec
  let sp := pipeSpecσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t) hposN
  have hk_le : k ≤ (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  have hgrp := MergeSpec.grp_lt_of_right sp hk_le
    (p := ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) hslot
    ⟨u, hu⟩ hklt_u
  -- q lies in the merged group of `u`
  have hqmem : q ∈ (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).get
      ⟨u, hu⟩).s := by
    rw [List.get_eq_getElem, huset]
    exact hqE
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩).s :=
    mem_mergedEntry_of_mem sp hqmem
  -- the next component's connections (via `pipeSeq_comp_succ`, defeq)
  have hgE_lt : (sp.grp ⟨u, hu⟩)
      < (msComponentTransition nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
          (σs) hposN).arity := by
    rw [msComponentTransition_arity_eqσ, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨u, hu⟩)
  have hq_compM : q ∈ (msComponentTransition nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
      (σs) hposN).sets ⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ :=
    nextComp_sets_memσ nba σs _ (w t) hposN ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩
      hgE_lt hq_merged
  have hq_comp : q ∈ (pipeSeqσ nba σs hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity) :=
    hq_compM
  have hj'_eq : j' = ⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      (((pipeSeqσ nba σs hne htotal w (t + 1)).comp).disjoint j' _ hne') hqj') hq_comp
  -- the rank-`k` position at the next level is the k-group
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length),
      (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).get ⟨l, hl⟩).r
        = v :=
    fun v hv => frozen_all_belowσ nba σs hne htotal w R ht hv
  have hgk_rank : (mergedEntry
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
            hkSl_lt⟩⟩).r = k :=
    mergedEntry_rank_eq_of_member sp hk_le _ hslot
  have hcount_eq : ((mergeSlice
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp).filter
        (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq sp hk_le hdist h_all
  have h_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup sp hdist)
  have hgK_lt : (sp.grp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩)
      < (msComponentTransition nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
          (σs) hposN).arity := by
    rw [msComponentTransition_arity_eqσ, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax _)
  have hcomp_rankM : (((msComponentTransition nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
      (σs) hposN).rank
      ⟨sp.grp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin _) : ℕ) = k := by
    refine (nextComp_rank_eqσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
            hkSl_lt⟩⟩ hgK_lt).trans ?_
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) (by
          rw [mergeSlice_length]
          exact Nat.lt_succ_of_le (sp.grp_le_grpMax _))]
    rw [mergeSlice_getElem
      (j := ⟨sp.grp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
            hkSl_lt⟩⟩) (hj := _)]
    rw [hgk_rank]
    exact hcount_eq
  have hcomp_rank : (((pipeSeqσ nba σs hne htotal w (t + 1)).comp.rank
      (⟨sp.grp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity)) : ℕ) = k :=
    hcomp_rankM
  have hri_eq : (rankIdxσ nba σs hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) : Fin _)
      = (⟨sp.grp ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
          hgK_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity) :=
    (((pipeSeqσ nba σs hne htotal w (t + 1)).comp).rank_injective
      (Fin.ext ((rankIdx_specσ nba σs hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega))).trans hcomp_rank.symm)))
  rw [hri_eq, hj'_eq]
  exact Fin.lt_def.mpr (by simpa only [Fin.val_mk] using hgrp)

/-- **Right side no-entry** (thesis det:1895–1898): a state reached from a
    node strictly right of the rank-`k` set lands strictly right of the
    rank-`k` set at the next level. -/
theorem right_no_entryσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regimeσ nba σs hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeqσ nba σs hne htotal w t).comp.arity)
    (hj : (rankIdxσ nba σs hne htotal w k t (le_trans R.hi₀ ht) (R.hlt t ht) : Fin _) < j)
    {q : Q} (hq : q ∈ reducedSucc nba ((pipeSeqσ nba σs hne htotal w t).comp) j (w t))
    (j' : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeqσ nba σs hne htotal w (t + 1)).comp.sets j') :
    (rankIdxσ nba σs hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) : Fin _) < j' :=
        by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeqσ nba σs hne htotal w t))
  -- the rank-k child position
  have hp_k : 2 * ((rankIdxσ nba σs hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).length := by
    rw [step_length]
    have := (rankIdxσ nba σs hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  have hrank_k : ((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))[
      2 * ((rankIdxσ nba σs hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1]'hp_k).r = k := by
    rw [step_entry_rightChild nba _ (w t) _ hp_k]
    exact rankIdx_specσ nba σs hne htotal w k t hi1 (R.hlt t ht)
  have huniq : ∀ (a b : ℕ)
      (ha : a < (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).length)
      (hb : b < (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).length),
      ((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))[a]'ha).r
        = ((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))[b]'hb).r → a = b := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (show ((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).map (·.r)).Pairwise (· ≠ ·)
        from step_ranks_nodup_gen nba _ (w t))
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt (by
          rw [List.getElem_map, List.getElem_map]; exact hab)
    · exact hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt (by
          rw [List.getElem_map, List.getElem_map]; exact hab.symm)
  have hkSl_lt : (kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length :=
    (kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).get
      ⟨kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_specσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hq' : q ∈ leftChild nba ((pipeSeqσ nba σs hne htotal w t).comp) j (w t)
      ∨ q ∈ rightChild nba ((pipeSeqσ nba σs hne htotal w t).comp) j (w t) := by
    have hqq := hq
    rw [reducedSucc_eq_leftChild_union_rightChild] at hqq
    exact hqq
  have hgtL : 2 * ((rankIdxσ nba σs hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < 2 * (j : ℕ) := by
    have := (rankIdxσ nba σs hne htotal w k t hi1 (R.hlt t ht)).isLt
    have := j.isLt
    have := hj
    omega
  have hgtR : 2 * ((rankIdxσ nba σs hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < 2 * (j : ℕ) + 1 := by
    have := j.isLt
    have := hj
    omega
  -- the child entry's pre-position and its state
  have hchild : (∃ (hpE : 2 * (j : ℕ)
        < (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).length),
      q ∈ ((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))[2 * (j : ℕ)]'hpE).s)
    ∨ (∃ (hpE : 2 * (j : ℕ) + 1
        < (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).length),
      q ∈ ((step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))[2 * (j : ℕ) + 1]'hpE).s) := by
    rcases hq' with hL | hR
    · have hpE : 2 * (j : ℕ)
          < (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).length := by
        rw [step_length]; have := j.isLt; omega
      refine Or.inl ⟨hpE, ?_⟩
      rw [step_entry_leftChild nba _ (w t) j hpE]; exact hL
    · have hpE : 2 * (j : ℕ) + 1
          < (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)).length := by
        rw [step_length]; have := j.isLt; omega
      refine Or.inr ⟨hpE, ?_⟩
      rw [step_entry_rightChild nba _ (w t) j hpE]; exact hR
  rcases hchild with ⟨hpE, hqE⟩ | ⟨hpE, hqE⟩
  · exact right_coreσ nba σs hne htotal w R ht hpE hqE
      (kSlot_lt_count_of_right (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))
        (step_pairwise_disjoint nba _ (w t))
        (2 * ((rankIdxσ nba σs hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1) hp_k hrank_k
        huniq (kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hkSl_lt hslot
        hpE hgtL)
      j' hqj'
  · exact right_coreσ nba σs hne htotal w R ht hpE hqE
      (kSlot_lt_count_of_right (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))
        (step_pairwise_disjoint nba _ (w t))
        (2 * ((rankIdxσ nba σs hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1) hp_k hrank_k
        huniq (kSlotσ nba σs hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hkSl_lt hslot
        hpE hgtR)
      j' hqj'

lemma bad_stepσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regimeσ nba σs hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeqσ nba σs hne htotal w t).comp.arity)
    (hj : ((pipeSeqσ nba σs hne htotal w t).comp.rank j : ℕ) < k) :
    ∃ j' : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity,
      ((pipeSeqσ nba σs hne htotal w (t + 1)).comp.rank j' : ℕ) < k
      ∧ dagEdgeσ nba σs hne htotal w t j j'
      ∧ ¬ dagMarkedσ nba σs hne htotal w t j j' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeqσ nba σs hne htotal w t))
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have hdom : k ≤ (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  -- the right child's surviving entry, with its exact rank
  obtain ⟨idx, hidx, hset, hrank⟩ :=
    rc_survives_position_exact nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t) k j hdom hj
  -- a non-accepting successor
  have hne_rc : (rightChild nba ((pipeSeqσ nba σs hne htotal w t).comp) j (w t)).Nonempty := by
    have hmem_rc : (⟨rightChild nba ((pipeSeqσ nba σs hne htotal w t).comp) j (w t),
        (((pipeSeqσ nba σs hne htotal w t).comp).rank j : ℕ)⟩ : PreEntry Q)
        ∈ step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t) :=
      rightChild_rank_is_original nba _ j (w t)
    exact nonempty_of_rank_lt_domRank _ _
      hmem_rc (by simpa only [Fin.val_eq_val] using lt_of_lt_of_le hj hdom)
  obtain ⟨q, hqR⟩ := hne_rc
  have hqΔ : q ∈ reducedSucc nba ((pipeSeqσ nba σs hne htotal w t).comp) j (w t) := hqR.1
  have hqF : q ∉ nba.accept := hqR.2
  -- the target position: the merged group of `idx`, normalized
  let sp := pipeSpecσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t) hposN
  have hk_le : k ≤ (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).domRank := hdom
  have hidx_m : idx <
      ((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).length :=
    hidx
  have hqmem : q ∈ (((prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice).get
      ⟨idx, hidx⟩).s := by
    rw [hset]
    exact ⟨hqR.1, hqR.2⟩
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩).s :=
    mem_mergedEntry_of_mem sp hqmem
  have hgrp_rank : (mergedEntry
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩).r
      = (((pipeSeqσ nba σs hne htotal w t).comp).rank j : ℕ) :=
    mergedEntry_rank_eq_of_member sp
        (by omega : (((pipeSeqσ nba σs hne htotal w t).comp).rank j : ℕ)
      ≤ (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).domRank) ⟨idx, hidx⟩ hrank
  have hgrp_lt : (sp.grp ⟨idx, hidx⟩)
      < (msComponentTransition nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t)
          (σs) hposN).arity := by
    rw [msComponentTransition_arity_eqσ, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨idx, hidx⟩)
  have hqj'' : q ∈ (pipeSeqσ nba σs hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity) :=
    nextComp_sets_memσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩ hgrp_lt hq_merged
  refine ⟨(⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity),
    ?_, ?_, ?_⟩
  · -- the target's dense rank stays below `k`
    have hcomp_rank : (((pipeSeqσ nba σs hne htotal w (t + 1)).comp.rank
        (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity)) :
            ℕ)
        = ((normalize (mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp)
            (w t))).slice sp)).get
            ⟨sp.grp ⟨idx, hidx⟩, by
              rw [normalize_length, mergeSlice_length]
              exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨idx, hidx⟩)⟩).r :=
      nextComp_rank_eqσ nba σs ((pipeSeqσ nba σs hne htotal w t).comp) (w t) hposN
        ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩ hgrp_lt
    rw [hcomp_rank]
    have h_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup sp hdist)
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeqσ nba σs hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp ⟨idx, hidx⟩) (by
        rw [mergeSlice_length]
        exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨idx, hidx⟩))]
    rw [mergeSlice_getElem (j := ⟨sp.grp ⟨idx, hidx⟩,
      mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩) (hj := _)]
    rw [hgrp_rank]
    have := merged_rank_below_count_le sp hdist
      (d := (((pipeSeqσ nba σs hne htotal w t).comp).rank j : ℕ))
    omega
  · -- the edge exists
    refine ⟨q, ?_⟩
    change q ∈ reducedSucc nba ((pipeSeqσ nba σs hne htotal w t).comp) j (w t)
      ∩ (pipeSeqσ nba σs hne htotal w (t + 1)).comp.sets
          (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity)
    exact ⟨hqΔ, hqj''⟩
  · -- the edge is unmarked
    intro hmarked
    exact hqF (hmarked (by
      change q ∈ reducedSucc nba ((pipeSeqσ nba σs hne htotal w t).comp) j (w t)
        ∩ (pipeSeqσ nba σs hne htotal w (t + 1)).comp.sets
            (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeqσ nba σs hne htotal w (t + 1)).comp.arity)
      exact ⟨hqΔ, hqj''⟩))



end LeanNbadet.Determinize.Completeness
