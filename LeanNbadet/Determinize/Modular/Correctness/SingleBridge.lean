/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Correctness.PriorityFacts
public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.MergeTransport
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Correctness.Soundness.BoundedMinimum
public import LeanNbadet.Determinize.Correctness.Soundness.Basic
public import LeanNbadet.Determinize.Correctness.ExecCorr
public import LeanNbadet.Prelim.Konig

/-!
# Single-tuple modular/base bridge

The priority-level bridge between the one-tuple modular construction and the
executable base `determinizeG` for an arbitrary compatible merge strategy:
step/run correspondence, equal priorities, and equal priority sequences.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

open MacroState

/-- The classical nonemptiness oracle, as a named function. -/
noncomputable def singleDec (Q : Type*) : ∀ s : Set Q, Decidable s.Nonempty :=
  fun s => Classical.propDecidable s.Nonempty

/-- **Single-setup priority bridge (genuine-event regime)**: when the base
    transition has a genuine event, the modular single priority equals the base
    priority. -/
lemma single_mPrio_base (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnd : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      < 2 * Fintype.card Q + 1) :
    mPrio nba (MacroState.single ps c) x dec
      = (prune (LeanNbadet.Determinize.step nba c x)).priority := by
  unfold mPrio
  rw [single_dominantRank nba c x (dec := dec) hnd, single_mGreen nba c x (dec := dec),
    prune_priority]
  have hnil : pruneA (LeanNbadet.Determinize.step nba c x) ≠ [] := by
    intro h
    rw [prune_domRank', h] at hnd
    change 2 * Fintype.card Q + 1 < 2 * Fintype.card Q + 1 at hnd
    omega
  rw [ite_eq_right hnil]
  have hmem : (prune (LeanNbadet.Determinize.step nba c x)).domRank
        ∈ pruneG (LeanNbadet.Determinize.step nba c x)
      ↔ (prune (LeanNbadet.Determinize.step nba c x)).domRank
          ∈ (prune (LeanNbadet.Determinize.step nba c x)).green := by
    rw [prune_green, Set.mem_ofPred_eq]
  by_cases hg : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      ∈ (prune (LeanNbadet.Determinize.step nba c x)).green
  · rw [ite_eq_left hg, ite_eq_left (hmem.mpr hg)]
  · rw [ite_eq_right hg, ite_eq_right (fun h => hg (hmem.mp h))]

/-- **Single-setup `dominantRank` in the `A = ∅` regime**: when the base transition has no
    genuine event (`pruneA = []`), the modular global `dominantRank` is the fresh rank
    `ps + arity` left in red by `relocate`'s appended empty set. -/
lemma single_dominantRank_of_A_empty (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hA : pruneA (LeanNbadet.Determinize.step nba c x) = []) :
    dominantRank nba (MacroState.single ps c) x dec = ps + c.arity := by
  classical
  have hg : (prune (LeanNbadet.Determinize.step nba c x)).green = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨a, ha⟩
    have hmem := (mem_pruneA (LeanNbadet.Determinize.step nba c x) a).mpr (Or.inl ha)
    rw [hA] at hmem
    exact nomatch hmem
  have hr : (prune (LeanNbadet.Determinize.step nba c x)).red = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨a, ha⟩
    have hmem := (mem_pruneA (LeanNbadet.Determinize.step nba c x) a).mpr (Or.inr ha)
    rw [hA] at hmem
    exact nomatch hmem
  have hgreen := single_mGreen nba c x (dec := dec)
  have hred := single_mRed nba c x (dec := dec)
  have hset : mEvents nba (MacroState.single ps c) x dec = {ps + c.arity} := by
    rw [mEvents, hgreen, hred, hg, hr]
    simp
  rw [dominantRank]
  rw [dite_eq_left (show (mEvents nba (MacroState.single ps c) x dec).Nonempty from
      ⟨ps + c.arity, by rw [hset]; simp⟩)]
  rw [hset, csInf_singleton]

/-- At `A = ∅`, every lawful merge is the identity on both the base and the
modular single-tuple side, even though their merge keys differ. -/
lemma single_mergedSlices_of_A_empty (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (LeanNbadet.Determinize.step nba c x)).slice.length)
    (hA : pruneA (LeanNbadet.Determinize.step nba c x) = [])
    (hpa : ps + c.arity ≤ 2 * Fintype.card Q) :
    mergedSlices nba (MacroState.single ps c) x dec σs 0
      = mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
          (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
            (prune (LeanNbadet.Determinize.step nba c x)).domRank
            (prune (LeanNbadet.Determinize.step nba c x)).green hne) := by
  have hslice := (single_pruneTuple_slice_green nba c x (dec := dec)).1
  have hm : 0 < (pruneTuple nba (MacroState.single ps c) x dec 0).slice.length := by
    rw [hslice]
    exact hne
  have hmk := single_dominantRank_of_A_empty nba c x (dec := dec) hA
  have hleft : mergedSlices nba (MacroState.single ps c) x dec σs 0
      = (pruneTuple nba (MacroState.single ps c) x dec 0).slice := by
    rw [mergedSlices_pos nba (MacroState.single ps c) x dec σs 0 hm]
    apply mergeSlice_eq_self_of_forall_lt
    intro i
    rw [hmk]
    have hentry := congrArg PreEntry.r (List.getElem_of_eq hslice i.isLt)
    have hi' : (i : ℕ) < (prune (LeanNbadet.Determinize.step nba c x)).slice.length := by
      simpa only [← hslice] using i.isLt
    have hb : ((prune (LeanNbadet.Determinize.step nba c x)).slice[i]'hi').r
        < ps + c.arity := by
      obtain ⟨e, he, her⟩ := List.mem_map.mp (prune_slice_ranks_subset
        (LeanNbadet.Determinize.step nba c x) _
        (List.mem_map.mpr ⟨_, List.getElem_mem hi', rfl⟩))
      exact Eq.subst (motive := fun r : ℕ => r < ps + c.arity) her
        (step_ranks_lt nba c x e he)
    exact Eq.subst (motive := fun r : ℕ => r < ps + c.arity) hentry.symm hb
  have hright : mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
      (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
        (prune (LeanNbadet.Determinize.step nba c x)).domRank
        (prune (LeanNbadet.Determinize.step nba c x)).green hne)
      = (prune (LeanNbadet.Determinize.step nba c x)).slice := by
    apply mergeSlice_eq_self_of_forall_lt
    intro i
    obtain ⟨e, he, her⟩ := List.mem_map.mp (prune_slice_ranks_subset
      (LeanNbadet.Determinize.step nba c x) _
      (List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩))
    have hi := step_ranks_lt nba c x e he
    rw [prune_domRank', hA]
    exact Eq.subst (motive := fun r : ℕ => r < 2 * Fintype.card Q + 1) her (by omega)
  rw [hleft, hslice, hright]

/-- The modular single-tuple merge agrees with the base merge for any strategy. -/
lemma single_mergedSlices_any (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (LeanNbadet.Determinize.step nba c x)).slice.length)
    (hpa : ps + c.arity ≤ 2 * Fintype.card Q) :
    mergedSlices nba (MacroState.single ps c) x dec σs 0
      = mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
          (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
            (prune (LeanNbadet.Determinize.step nba c x)).domRank
            (prune (LeanNbadet.Determinize.step nba c x)).green hne) := by
  by_cases hA : pruneA (LeanNbadet.Determinize.step nba c x) = []
  · exact single_mergedSlices_of_A_empty nba c x σs hne hA hpa
  · exact single_mergedSlices nba c x σs hne
      (domRank_lt_sentinel_of_pruneA_ne_nil nba c x hA hpa)

/-- The modular single-tuple run for an arbitrary merge strategy. -/
noncomputable def singleRunAny (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ℕ → MacroState Q (ModularSetup.single (Q := Q)) :=
  fun n => mRun nba σs (singleDec Q) (mInit nba (ModularSetup.single (Q := Q))) w n

/-- The base macro-state sequence for an arbitrary merge strategy. -/
noncomputable def singleBaseAny (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ℕ → Soundness.MacroStateAt Q :=
  fun n => Soundness.macroStateSequence nba σs (Packaging.initialMacroState nba hne) w
    (Packaging.htrans_of_total nba htotal w) n

/-- The pool size of any strategy's base run is bounded by the state count. -/
lemma singleBaseAny_poolSize_le_card (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (n : ℕ) : (singleBaseAny nba σs w hne htotal n).poolSize ≤ Fintype.card Q := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change (Packaging.initialMacroState nba hne).poolSize ≤ Fintype.card Q
    rw [Packaging.initialMacroState_poolSize]
    obtain ⟨q, -⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨q⟩
  · exact Soundness.macroStateSequence_poolSize_le_card nba σs
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n hn

theorem mRun_single_corr_any (nba : NA.Buchi Q Symbol) [Fintype Q] (σsAbs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, ∃ (p : ℕ) (c : Component Q p),
      mRun nba σsAbs
          (fun s => Classical.propDecidable s.Nonempty)
          (mInit nba (ModularSetup.single (Q := Q))) w n
        = MacroState.single p c
      ∧ p = ((Soundness.macroStateSequence nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).poolSize)
      ∧ c.arity = ((Soundness.macroStateSequence nba σsAbs
          (Packaging.initialMacroState nba hne) w
          (Packaging.htrans_of_total nba htotal w) n).comp).arity
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSequence nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          c.sets ⟨j, h₁⟩ = ((Soundness.macroStateSequence nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).sets ⟨j, h₂⟩)
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSequence nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          (c.rank ⟨j, h₁⟩ : ℕ) = (((Soundness.macroStateSequence nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).rank ⟨j, h₂⟩ : ℕ)) := by
  set base := Soundness.macroStateSequence nba σsAbs
    (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) with hbase
  intro n
  induction n with
  | zero =>
    refine ⟨1, startComponent nba hne, mInit_single_eq nba hne, rfl, rfl, ?_, ?_⟩
    · intro j h₁ h₂; rfl
    · intro j h₁ h₂; rfl
  | succ n ih =>
    obtain ⟨p, c, hrun, hp, har, hsets, hrank⟩ := ih
    subst hp
    have hstepEq : LeanNbadet.Determinize.step nba c (w n)
        = LeanNbadet.Determinize.step nba (base n).comp (w n) :=
      step_eq_of_compData har hsets hrank (w n)
    have hposM : 0 < (prune (LeanNbadet.Determinize.step nba c (w n))
        (dec := fun s => Classical.propDecidable s.Nonempty)).slice.length := by
      have h := Packaging.htrans_of_total nba htotal w n (base n)
      rw [normalize_length, ← hstepEq] at h
      exact h
    obtain ⟨c', heq', hcomp'⟩ := mTransition_single_eq_single nba c (w n)
      (fun s => Classical.propDecidable s.Nonempty) σsAbs hposM
    have hbaseSucc : base (n + 1)
        = Soundness.macroTransition nba (base n) (w n) σsAbs
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      rw [hbase]
      exact Soundness.macroStateSequence_succ nba σsAbs
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
    have hpcard : (base n).poolSize ≤ Fintype.card Q := by
      dsimp only [base]
      exact singleBaseAny_poolSize_le_card nba σsAbs w hne htotal n
    have harcard : (base n).comp.arity ≤ Fintype.card Q :=
      Component.arity_le_card (base n).comp
    have hpa : (base n).poolSize + c.arity ≤ 2 * Fintype.card Q := by
      rw [har]
      nlinarith
    have hps : (MComponent.ofComponent c').toPreSlice
        = transSliceM nba (base n).comp (w n) σsAbs
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      classical
      rw [hcomp', single_finalComp_toPreSlice,
        single_mergedSlices_any nba c (w n)
          (dec := fun s => Classical.propDecidable s.Nonempty) σsAbs hposM hpa]
      unfold transSliceM
      exact congrArg normalize (choose_mergeSlice_congr
        (ps₁ := (prune (LeanNbadet.Determinize.step nba c (w n))).slice)
        (ps₂ := (prune (LeanNbadet.Determinize.step nba (base n).comp (w n))).slice)
        σsAbs (by rw [hstepEq]) (by rw [hstepEq]) (by rw [hstepEq]) hposM _)
    have hlenT : (transSliceM nba (base n).comp (w n) σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).length = c'.arity := by
      rw [← hps, MComponent.toPreSlice_length]
      rfl
    have hpoolEq : mPool nba (MacroState.single (base n).poolSize c) (w n)
        (fun s => Classical.propDecidable s.Nonempty) σsAbs
        = (transSliceM nba (base n).comp (w n) σsAbs
          (Packaging.htrans_of_total nba htotal w n (base n))).length := by
      rw [MacroState.mPool, allRanks_single, List.length_map]
      have h2 : (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
          (fun s => Classical.propDecidable s.Nonempty) σsAbs 0).length
          = c'.arity := by
        rw [show (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
            (fun s => Classical.propDecidable s.Nonempty) σsAbs 0).length
            = (finalComp nba (MacroState.single (base n).poolSize c) (w n)
              (fun s => Classical.propDecidable s.Nonempty) σsAbs 0).arity
            from rfl,
          ← hcomp', MComponent.ofComponent_arity]
      rw [h2, hlenT]
    refine ⟨_, c', ?_, ?_, ?_, ?_, ?_⟩
    · rw [MacroState.mRun_succ, hrun, heq']
    · rw [hbaseSucc]
      exact hpoolEq
    · rw [hbaseSucc]
      change c'.arity = (transSliceM nba (base n).comp (w n) σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).length
      exact hlenT.symm
    · intro j h₁ h₂
      change c'.sets ⟨j, h₁⟩ = ((transSliceM nba (base n).comp (w n)
        σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).s
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            σsAbs (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.s hget
    · intro j h₁ h₂
      change (c'.rank ⟨j, h₁⟩ : ℕ) = (((transSliceM nba (base n).comp (w n)
        σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).r : ℕ)
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            σsAbs (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.r hget

lemma single_mPrio_base_all_any (nba : NA.Buchi Q Symbol) [Fintype Q] (σsAbs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    mPrio nba (singleRunAny nba σsAbs w n) (w n) (singleDec Q)
      = (prune (step nba ((singleBaseAny nba σsAbs w hne htotal n).comp) (w n))
          (dec := singleDec Q)).priority := by
  classical
  let base : Soundness.MacroStateAt Q :=
    Soundness.macroStateSequence nba σsAbs
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
  change mPrio nba (singleRunAny nba σsAbs w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  obtain ⟨p, c, hrun, hpool, har, hsets, hrank⟩ := mRun_single_corr_any nba σsAbs w hne htotal n
  have hpool' : p = base.poolSize := hpool
  subst hpool'
  have hstep : step nba c (w n) = step nba base.comp (w n) :=
    step_eq_of_compData har hsets hrank (w n)
  have hpcard : base.poolSize ≤ Fintype.card Q := by
    dsimp only [base]
    exact singleBaseAny_poolSize_le_card nba σsAbs w hne htotal n
  have harcard : base.comp.arity ≤ Fintype.card Q := by
    dsimp only [base]
    exact Component.arity_le_card (singleBaseAny nba σsAbs w hne htotal n).comp
  have harc : c.arity ≤ Fintype.card Q := by rw [har]; exact harcard
  rw [singleRunAny]
  change mPrio nba (mRun nba σsAbs
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  rw [hrun]
  by_cases hA : pruneA (step nba c (w n)) = []
  · have hA' : pruneA (step nba base.comp (w n)) = [] := by rw [← hstep]; exact hA
    have hgreenEq := single_mGreen nba c (w n) (dec := singleDec Q)
    have hgreen : mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) = ∅ := by
      rw [hgreenEq, hstep]
      exact prune_green_eq_empty_of_A_empty nba _ _ hA'
    have hmk := single_dominantRank_of_A_empty nba c (w n) (dec := singleDec Q) hA
    unfold mPrio
    rw [hmk]
    have hnotgreen : base.poolSize + c.arity
        ∉ mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) := by
      rw [hgreen]; simp
    dsimp only
    rw [ite_eq_right hnotgreen]
    rw [prune_priority_of_A_empty nba base.comp (w n) (dec := singleDec Q) hA']
    rw [har]
  · have hpa : base.poolSize + c.arity ≤ 2 * Fintype.card Q := by
      nlinarith [hpcard, harc]
    have hdom := domRank_lt_sentinel_of_pruneA_ne_nil nba c (w n) hA hpa
    rw [single_mPrio_base nba c (w n) (dec := singleDec Q) hdom, hstep]

/-- The modular single-tuple DPA and executable base DPA have identical
priority sequences for every compatible strategy pair. -/
theorem mDPA_single_prioSeq_eq_determinizeG_any [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σs σsAbs) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q) σsAbs).prioSeq w
      = (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)).prioSeq w := by
  funext n
  rw [mDPA_prioSeq]
  rw [prioSeq_eq_pipeline_G nba σs σsAbs hσ htotal hne w n]
  exact single_mPrio_base_all_any nba σsAbs w hne htotal n

end LeanNbadet.Determinize
