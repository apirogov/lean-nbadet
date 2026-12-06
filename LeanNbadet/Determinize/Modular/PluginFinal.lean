/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginCore
public import LeanNbadet.Automata.Dpa
public import LeanNbadet.Determinize.Modular.Dpa

/-!
# Proof-carrying plugin successor states

The generic core computes a raw `FinalState` without the component invariants.
This file adds the proof-carrying version of the merged/reranked components, so
the plugin transition can be iterated as a DPA.  The construction is the
plugin-parametric analogue of `MacroState.finalComp`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

/-- Two modular components with the same arity and pre-slice are equal. -/
lemma MComponent.eq_of_toPreSlice_eq {poolSize : ℕ} {c d : MComponent Q poolSize}
    (hlen : c.arity = d.arity) (h : c.toPreSlice = d.toPreSlice) : c = d := by
  rcases c with ⟨⟨ca, cs, cr, cri, cd⟩⟩
  rcases d with ⟨⟨da, ds, dr, dri, dd⟩⟩
  simp only [MComponent.toPreSlice] at hlen h
  cases hlen
  rw [List.ofFn_inj] at h
  have hs : cs = ds := funext fun i => congrArg PreEntry.s (congrFun h i)
  have hrval : (fun i : Fin ca => (cr i).val) = fun i => (dr i).val :=
    funext fun i => congrArg PreEntry.r (congrFun h i)
  have hr : cr = dr := funext fun i => Fin.ext (congrFun hrval i)
  subst hs
  subst hr
  rfl

/-- Two modular components with the same pre-slice are equal. -/
lemma MComponent.eq_of_toPreSlice_eq' {poolSize : ℕ} {c d : MComponent Q poolSize}
    (h : c.toPreSlice = d.toPreSlice) : c = d := by
  apply MComponent.eq_of_toPreSlice_eq
  · have hlen := congrArg List.length h
    simpa [MComponent.toPreSlice] using hlen
  · exact h

lemma rejecting_relocComp_eq_standard {σ : ModularSetup Q} (s : RawState Q σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol) (i : Fin σ.m) :
    s.relocComp (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i
      = standardRelocate (s.stepComp (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i)
          (s.Wi (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i)
          (s.Snew (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i)
          (s.stepPool + i.val) (s.stepPool + σ.m)
          (by have := i.isLt; omega) (by omega) (by omega)
          (by
            rw [RawState.Snew]
            refine Set.disjoint_left.mpr ?_
            intro q hq hq'
            exact hq.2 hq') := by
  simp only [RawState.relocComp, RawState.relocCompOf, RawState.relocCompStoreOf,
    RawState.stepComp, rejectingPlugin, standardComponentRule]

lemma rejecting_stepComp_eq_mStep {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) :
    RawState.stepComp (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i =
      (show MComponent Q s.stepPool from (MacroState.mStep nba s x).comps i) :=
  base_stepComp_eq_mStep nba s x i

lemma rejecting_Wi_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) :
    RawState.Wi (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i
      = Relocate.Wi σ (fun j => (MacroState.mStep nba s x).comps j) i := by
  simp only [RawState.Wi, Relocate.Wi]
  rw [show RawState.stepComp (RawState.ofMacroState s) rejectingPlugin nba x i
      = RawState.stepComp (RawState.ofMacroState s) basePlugin nba x i from rfl]
  rw [base_stepComp_eq_mStep]
  rfl

lemma rejecting_Wall_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) :
    RawState.Wall (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x
      = Relocate.Wall σ (fun j => (MacroState.mStep nba s x).comps j)
          (nba.setImage s.buffer x) := by
  simp only [RawState.Wall, Relocate.Wall, Relocate.W0, RawState.stepStore, RawState.stepStoreOf,
    rejectingPlugin, rejectingStoreRule]
  rfl

lemma rejecting_Snew_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) :
    RawState.Snew (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i
      = Relocate.Snew σ (fun j => (MacroState.mStep nba s x).comps j)
          (nba.setImage s.buffer x) i := by
  simp only [RawState.Snew, Relocate.Snew, RawState.Wall, Relocate.Wall,
    Relocate.W0, RawState.stepStore, RawState.stepStoreOf, rejectingPlugin, rejectingStoreRule]
  rfl

/-- `rawOffsetNatOf` depends only on component pre-slices. -/
lemma rawOffsetNatOf_congr {σ : ModularSetup Q} {poolSize poolSize' : ℕ}
    {comps : Fin σ.m → MComponent Q poolSize}
    {comps' : Fin σ.m → MComponent Q poolSize'}
    (h : ∀ i, (comps i).toPreSlice = (comps' i).toPreSlice) :
    ∀ {n : ℕ} (hn : n ≤ σ.m), rawOffsetNatOf comps n hn = rawOffsetNatOf comps' n hn := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rawOffsetNatOf, rawOffsetNatOf, ih (Nat.le_of_succ_le hn)]
    congr 1
    have hlen := congrArg List.length (h ⟨n, Nat.lt_of_succ_le hn⟩)
    simpa [MComponent.toPreSlice] using hlen

/-- Raw states are equal when their pool, store, step pool and component
    pre-slices agree. -/
lemma eq_of_data {s t : RawState Q σ}
    (hpool : s.poolSize = t.poolSize) (hstore : s.store = t.store)
    (hstep : s.stepPool = t.stepPool)
    (hcomps : ∀ i, (s.comps i).toPreSlice = (t.comps i).toPreSlice) : s = t := by
  rcases s with ⟨sp, sc, st, ssp, sb⟩
  rcases t with ⟨tp, tc, tt, tsp, tb⟩
  simp only at hpool hstore hstep hcomps
  subst hpool
  have hfun : sc = tc := funext fun i => MComponent.eq_of_toPreSlice_eq' (hcomps i)
  subst hfun
  subst hstore
  subst hstep
  rfl

/-- Rejecting-plugin relocation has the same component slice as `mReloc`. -/
lemma rejecting_relocComp_toPreSlice_eq {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) :
    (RawState.relocComp (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice := by
  let t : StepState Q σ := MacroState.mStep nba s x
  have hc : RawState.stepComp (RawState.ofMacroState s) rejectingPlugin nba x i = t.comps i := by
    change RawState.stepComp (RawState.ofMacroState s) basePlugin nba x i = t.comps i
    exact base_stepComp_eq_mStep nba s x i
  have hw : RawState.Wi (RawState.ofMacroState s) rejectingPlugin nba x i
      = Relocate.Wi σ t.comps i := by
    simp only [RawState.Wi, Relocate.Wi]
    rw [show RawState.stepComp (RawState.ofMacroState s) rejectingPlugin nba x i
        = RawState.stepComp (RawState.ofMacroState s) basePlugin nba x i from rfl]
    rw [base_stepComp_eq_mStep]
    rfl
  have hs : RawState.Snew (RawState.ofMacroState s) rejectingPlugin nba x i
      = Relocate.Snew σ t.comps t.buffer i := rejecting_Snew_eq nba s x i
  rw [rejecting_relocComp_eq_standard]
  simp only [hc, hw, hs]
  have hin : Disjoint (Relocate.Snew σ t.comps t.buffer i) (t.comps i).Qt := by
    rw [Relocate.Snew]
    refine Set.disjoint_left.mpr ?_
    intro q hq hq'
    exact hq.2 hq'
  have hrel : (MacroState.mReloc nba s x).comps i
      = standardRelocate (t.comps i) (Relocate.Wi σ t.comps i)
          (Relocate.Snew σ t.comps t.buffer i)
          (t.poolSize + i.val) (t.poolSize + σ.m)
          (by omega) (by omega) (by omega) hin := by
    unfold MacroState.mReloc
    exact standardRelocate_eq_relocatedComp_of t i (by omega) (by omega) (by omega) hin
  simp only [hrel]
  rfl

lemma rejecting_green_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.green (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x dec
      = MacroState.mGreen nba s x dec := by
  simp only [RawState.green_eq, MacroState.mGreen]
  apply Set.iUnion_congr
  intro i
  change (prune ((RawState.relocComp (RawState.ofMacroState s) rejectingPlugin nba x i).toPreSlice)
      (dec := dec)).green
    = (prune (((MacroState.mReloc nba s x).comps i).toPreSlice) (dec := dec)).green
  rw [rejecting_relocComp_toPreSlice_eq]

lemma rejecting_red_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.red (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x dec
      = MacroState.mRed nba s x dec := by
  simp only [RawState.red_eq, MacroState.mRed]
  apply Set.iUnion_congr
  intro i
  change (prune ((RawState.relocComp (RawState.ofMacroState s) rejectingPlugin nba x i).toPreSlice)
      (dec := dec)).red
    = (prune (((MacroState.mReloc nba s x).comps i).toPreSlice) (dec := dec)).red
  rw [rejecting_relocComp_toPreSlice_eq]

lemma rejecting_events_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.events (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x dec
      = MacroState.mEvents nba s x dec := by
  simp only [RawState.events, RawState.eventsOf_eq, MacroState.mEvents]
  rw [rejecting_green_eq nba s x dec, rejecting_red_eq nba s x dec]

lemma rejecting_pruneComp_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) :
    RawState.pruneComp (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x dec i
      = MacroState.mPruneOf nba s x dec i := by
  simp only [RawState.pruneComp, RawState.pruneCompOf, MacroState.mPruneOf,
    MComponent.mPrune]
  rw [rejecting_relocComp_toPreSlice_eq]

lemma rejecting_mK_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.mK (RawState.ofMacroState s) rejectingPlugin nba x dec
      = MacroState.mK nba s x dec := by
  simp only [RawState.mK, MacroState.mK]
  rw [rejecting_events_eq nba s x dec]
  rfl

lemma rejecting_merged_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    RawState.merged (RawState.ofMacroState s) rejectingPlugin nba x dec σs i
      = MacroState.mergedSlices nba s x dec σs i := by
  simp only [RawState.merged, RawState.mergedOf, MacroState.mergedSlices]
  rw [rejecting_pruneComp_eq nba s x dec i, rejecting_mK_eq nba s x dec,
    rejecting_green_eq nba s x dec]

lemma rejecting_allRanks_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) :
    RawState.allRanks (RawState.ofMacroState s) rejectingPlugin nba x dec σs
      = MacroState.allRanks nba s x dec σs := by
  simp only [RawState.allRanks, MacroState.allRanks]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  rw [rejecting_merged_eq nba s x dec σs i]

lemma rejecting_finalComp_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    RawState.finalComp (RawState.ofMacroState s) rejectingPlugin nba x dec σs i
      = RawComp.ofMComponent (MacroState.finalComp nba s x dec σs i) := by
  apply RawComp.ext
  simp [RawState.finalComp, RawComp.ofMComponent, MacroState.finalComp,
    MComponent.toPreSlice, rejecting_merged_eq nba s x dec σs i,
    rejecting_allRanks_eq nba s x dec σs]

lemma rejecting_stepStore_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) :
    RawState.stepStore (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x
      = nba.setImage s.buffer x := rfl

lemma rejecting_relocState_store_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) :
    (RawState.relocState (RawState.ofMacroState s)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x).store
      = (MacroState.mReloc nba s x).buffer := by
  simp only [RawState.relocState, RawState.stepStore, RawState.stepStoreOf,
    RawState.relocCompStore, RawState.relocCompStoreOf]
  rw [show (RawState.ofMacroState s).store = s.buffer from rfl]
  simp only [rejecting_Wi_eq]
  simp only [rejectingPlugin, standardComponentRule, rejectingStoreRule,
    MacroState.mReloc, MacroState.mStep, MacroState.relocate,
    Relocate.Bcircle, Relocate.W0, Set.iUnion_empty, Set.sdiff_empty, Set.union_empty]
  rfl

namespace RawState

variable [Fintype Q] {σ : ModularSetup Q} (s : RawState Q σ)

lemma merged_pos (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (s.pruneComp p nba x dec i).slice.length) :
    s.merged p nba x dec σs i =
      mergeSlice (s.pruneComp p nba x dec i).slice
        (σs.choose (s.pruneComp p nba x dec i).slice (s.mK p nba x dec)
          (s.green p nba x dec) hm) := by
  rw [merged_eq]
  exact mergedPosOf _ _ _ _ hm

lemma merged_neg (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : ¬ 0 < (s.pruneComp p nba x dec i).slice.length) :
    s.merged p nba x dec σs i = [] := by
  rw [merged_eq]
  exact mergedNegOf _ _ _ _ hm

/-- Merged ranks come from the pruned slice's ranks. -/
lemma merged_ranks_subset (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    ∀ r ∈ (s.merged p nba x dec σs i).map (·.r),
      r ∈ (s.pruneComp p nba x dec i).slice.map (·.r) := by
  intro r hr
  by_cases hm : 0 < (s.pruneComp p nba x dec i).slice.length
  · rw [merged_pos s p nba x dec σs i hm] at hr
    exact mergeSlice_ranks_subset _ _ hr
  · rw [merged_neg s p nba x dec σs i hm] at hr
    exact absurd hr (by simp)

/-- Merged ranks within a tuple are distinct. -/
lemma merged_ranks_nodup (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    ((s.merged p nba x dec σs i).map (·.r)).Nodup := by
  by_cases hm : 0 < (s.pruneComp p nba x dec i).slice.length
  · rw [merged_pos s p nba x dec σs i hm]
    exact mergeSlice_ranks_nodup _
      (ranks_injective_of_map_nodup
        (prune_ranks_nodup _ (toPreSlice_ranks_nodup _)))
  · rw [merged_neg s p nba x dec σs i hm]
    simp

/-- Merged sets within a tuple are pairwise disjoint. -/
lemma merged_pairwise_disjoint (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (s.merged p nba x dec σs i).Pairwise (fun a b => Disjoint a.s b.s) := by
  by_cases hm : 0 < (s.pruneComp p nba x dec i).slice.length
  · rw [merged_pos s p nba x dec σs i hm]
    exact mergeSlice_pairwise_disjoint _
      (prune_slice_pairwise_disjoint _ (toPreSlice_pairwise_disjoint _))
  · rw [merged_neg s p nba x dec σs i hm]
    simp

/-- Every merged set is nonempty. -/
lemma merged_entries_nonempty (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    ∀ e ∈ s.merged p nba x dec σs i, e.s.Nonempty := by
  intro e he
  by_cases hm : 0 < (s.pruneComp p nba x dec i).slice.length
  · rw [merged_pos s p nba x dec σs i hm] at he
    exact mergeSlice_keeps_nonempty _
      (fun e' he' => prune_keeps_nonempty _ (dec := dec) e' he') e he
  · rw [merged_neg s p nba x dec σs i hm] at he
    exact absurd he (by simp)

/-- Every merged rank comes from the relocated component's rank set. -/
lemma merged_rank_mem_reloc (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (s.merged p nba x dec σs i).length) :
    ∃ k : Fin ((s.relocComp p nba x i).arity),
      (((s.relocComp p nba x i).rank k).val
        = ((s.merged p nba x dec σs i).get j).r) := by
  have hm1 : ((s.merged p nba x dec σs i).get j).r
      ∈ (s.pruneComp p nba x dec i).slice.map (·.r) :=
    merged_ranks_subset s p nba x dec σs i _
      (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
  have hm2 : ((s.merged p nba x dec σs i).get j).r
      ∈ ((s.relocComp p nba x i).toPreSlice.map (·.r)) :=
    prune_slice_ranks_subset _ _ hm1
  rw [List.mem_map] at hm2
  obtain ⟨e, he, her⟩ := hm2
  rw [MComponent.toPreSlice, List.mem_ofFn] at he
  obtain ⟨k, rfl⟩ := he
  exact ⟨k, her⟩

/-- Merged ranks of tuple `i` belong to the global rank pool. -/
lemma mem_allRanks_get (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (s.merged p nba x dec σs i).length) :
    ((s.merged p nba x dec σs i).get j).r ∈ s.allRanks p nba x dec σs := by
  rw [RawState.allRanks]
  refine List.mem_flatten.mpr ⟨(s.merged p nba x dec σs i).map (·.r), ?_, ?_⟩
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩

/-- Every merged set is contained in the relocated tuple's tracked set. -/
lemma merged_entry_s_subset (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) {e : PreEntry Q} (he : e ∈ s.merged p nba x dec σs i) :
    e.s ⊆ (s.relocComp p nba x i).Qt := by
  by_cases hm : 0 < (s.pruneComp p nba x dec i).slice.length
  · rw [merged_pos s p nba x dec σs i hm] at he
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
    rw [← hje]
    have hsub := mergeSlice_entry_s_subset _
      (⟨j, hj⟩ : Fin (mergeSlice _ _).length)
    intro q hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hsub hq)
    have hpr := prune_slice_entry_s_subset (s.relocComp p nba x i).toPreSlice k
    have hq' := hpr hk
    rwa [MacroState.toPreSlice_Qt] at hq'
  · rw [merged_neg s p nba x dec σs i hm] at he
    exact absurd he (by simp)

/-- Proof-carrying final component for tuple `i` after merge and reranking. -/
noncomputable def finalCompC (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : MComponent Q (s.allRanks p nba x dec σs).length where
  arity := (s.merged p nba x dec σs i).length
  sets := fun j => ((s.merged p nba x dec σs i).get j).s
  rank := fun j =>
    ⟨rankShift (s.allRanks p nba x dec σs) ((s.merged p nba x dec σs i).get j).r,
      rankShift_lt_length (mem_allRanks_get s p nba x dec σs i j)⟩
  rank_injective := by
    intro j k h
    have hmemj := mem_allRanks_get s p nba x dec σs i j
    have hmemk := mem_allRanks_get s p nba x dec σs i k
    have hraw : ((s.merged p nba x dec σs i).get j).r
        = ((s.merged p nba x dec σs i).get k).r :=
      rankShift_inj_of_mem hmemj hmemk (congrArg Fin.val h)
    have hnod := merged_ranks_nodup s p nba x dec σs i
    by_contra hjk
    have hraw' : (List.map (·.r) (s.merged p nba x dec σs i))[j.1]'(by simp)
        = (List.map (·.r) (s.merged p nba x dec σs i))[k.1]'(by simp) := by
      simpa only [List.getElem_map, List.get_eq_getElem] using hraw
    exact (pointwise_ne_of_nodup hnod j.1 k.1 (by simp) (by simp)
      (fun hh => hjk (Fin.ext hh))) hraw'
  disjoint := by
    intro j k hjk
    have hpair := merged_pairwise_disjoint s p nba x dec σs i
    rcases Nat.lt_or_gt_of_ne (fun hh => hjk (Fin.ext hh)) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpair j.1 k.1 j.2 k.2 hlt
    · exact Disjoint.symm (List.pairwise_iff_getElem.mp hpair k.1 j.1 k.2 j.2 hgt)


@[simp] lemma finalCompC_toPreSlice (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (s.finalCompC p nba x dec σs i).toPreSlice
      = (s.finalComp p nba x dec σs i).entries := rfl

lemma finalCompC_Qt_subset (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (s.finalCompC p nba x dec σs i).Qt ⊆ (s.relocComp p nba x i).Qt := by
  intro q hq
  simp only [MComponent.Qt, Set.mem_iUnion] at hq
  obtain ⟨j, hj⟩ := hq
  exact merged_entry_s_subset s p nba x dec σs i (List.get_mem _ _) hj

/-- Final reranking preserves rank-set disjointness. -/
lemma finalCompC_rank_disjoint (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hreloc : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint ((s.relocState p nba x).comps i).rankSet
        ((s.relocState p nba x).comps j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.finalCompC p nba x dec σs i).rankSet
        (s.finalCompC p nba x dec σs j).rankSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hri hrj
  simp only [MComponent.rankSet, Set.mem_range] at hri hrj
  obtain ⟨a, ha⟩ := hri
  obtain ⟨b, hb⟩ := hrj
  have hma := RawState.mem_allRanks_get s p nba x dec σs i a
  have hmb := RawState.mem_allRanks_get s p nba x dec σs j b
  have hval : rankShift (s.allRanks p nba x dec σs)
      ((s.merged p nba x dec σs i).get a).r
      = rankShift (s.allRanks p nba x dec σs)
        ((s.merged p nba x dec σs j).get b).r := by
    have h1 := congrArg Fin.val ha
    have h2 := congrArg Fin.val hb
    exact h1.trans h2.symm
  have hraw := rankShift_inj_of_mem hma hmb hval
  obtain ⟨ka, hka⟩ := RawState.merged_rank_mem_reloc s p nba x dec σs i a
  obtain ⟨kb, hkb⟩ := RawState.merged_rank_mem_reloc s p nba x dec σs j b
  have heq : ((s.relocState p nba x).comps i).rank ka
      = ((s.relocState p nba x).comps j).rank kb :=
    Fin.ext (hka.trans (hraw.trans hkb.symm))
  exact (Set.disjoint_left.mp (hreloc i j hij) ⟨ka, rfl⟩) ⟨kb, heq.symm⟩

/-- The proof-carrying generic transition: merge, rerank, and keep the
    store-aware relocation result. -/
noncomputable def finalStep (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    RawState Q σ where
  poolSize := (s.allRanks p nba x dec σs).length
  comps := fun i => s.finalCompC p nba x dec σs i
  store := (s.relocState p nba x).store
  stepPool := (s.allRanks p nba x dec σs).length
    + rawOffsetNatOf (fun i => s.finalCompC p nba x dec σs i) σ.m le_rfl
  stepPool_bound := by
    intro i
    have h := rawOffsetNatOf_add_arity_le_total
      (comps := fun i => s.finalCompC p nba x dec σs i) i
    omega
  rank_disjoint := finalCompC_rank_disjoint p nba s x dec σs
    (s.relocState p nba x).rank_disjoint


/-- Iterated proof-carrying plugin transition. -/
noncomputable def run (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) : ℕ → RawState Q σ :=
  Nat.rec s0 fun n s => s.finalStep p nba (w n) dec σs


@[simp] lemma run_zero (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) :
    run p nba dec σs s0 w 0 = s0 := rfl

@[simp] lemma run_succ (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) (n : ℕ) :
    run p nba dec σs s0 w (n + 1)
      = (run p nba dec σs s0 w n).finalStep p nba (w n) dec σs := rfl


/-- The proof-carrying final step refines the raw generic transition: pool,
    store and component pre-slices agree. -/
lemma finalStep_refines_transition (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (s.finalStep p nba x dec σs).poolSize = (s.transition p nba x dec σs).poolSize ∧
    (s.finalStep p nba x dec σs).store = (s.transition p nba x dec σs).store ∧
    ∀ i : Fin σ.m,
      ((s.finalStep p nba x dec σs).comps i).toPreSlice
        = ((s.transition p nba x dec σs).comps i).entries :=
  ⟨rfl, rfl, fun _ => rfl⟩


/-- Base-plugin one-step correspondence at the slice level: the proof-carrying
    final step agrees with `mTransition` on pool size, buffer and every
    component's pre-slice.  The `Fintype Q` instance is needed to elaborate the
    prune sentinel inside `mTransition`, although it does not occur in the
    resulting proposition. -/
@[nolint unusedArguments]
theorem base_finalStep_corresponds {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (hbuffer : s.buffer = ∅) (hU : Relocate.U σ = Set.univ)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    ((RawState.ofMacroState s).finalStep (basePlugin (Q := Q) (Symbol := Symbol))
        nba x dec σs).poolSize
      = (MacroState.mTransition nba s x dec σs).poolSize ∧
    ((RawState.ofMacroState s).finalStep (basePlugin (Q := Q) (Symbol := Symbol))
        nba x dec σs).store
      = (MacroState.mTransition nba s x dec σs).buffer ∧
    ∀ i : Fin σ.m,
      (((RawState.ofMacroState s).finalStep (basePlugin (Q := Q) (Symbol := Symbol))
        nba x dec σs).comps i).toPreSlice
        = ((MacroState.mTransition nba s x dec σs).comps i).toPreSlice := by
  have h := base_transition_eq nba s x hbuffer hU dec σs
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg FinalState.poolSize h
  · exact congrArg FinalState.store h
  · intro i
    have hc := congrFun (congrArg FinalState.comps h) i
    change (((RawState.ofMacroState s).transition basePlugin nba x dec σs).comps i).entries
      = ((MacroState.mTransition nba s x dec σs).comps i).toPreSlice
    rw [hc]
    rfl


/-- Base-plugin one-step equality: for an empty buffer and full responsibility
    coverage, the proof-carrying final step is exactly the `mTransition`
    macro-state. -/
@[nolint unusedArguments]
theorem base_finalStep_eq_ofMacroState {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (hbuffer : s.buffer = ∅) (hU : Relocate.U σ = Set.univ)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (RawState.ofMacroState s).finalStep (basePlugin (Q := Q) (Symbol := Symbol))
        nba x dec σs
      = RawState.ofMacroState (MacroState.mTransition nba s x dec σs) := by
  have hcorr := base_finalStep_corresponds nba s x hbuffer hU dec σs
  apply eq_of_data hcorr.1 hcorr.2.1 ?_ hcorr.2.2
  change ((RawState.ofMacroState s).allRanks (basePlugin (Q := Q) (Symbol := Symbol))
      nba x dec σs).length
      + rawOffsetNatOf (fun i => (RawState.ofMacroState s).finalCompC
          (basePlugin (Q := Q) (Symbol := Symbol)) nba x dec σs i) σ.m le_rfl
    = (MacroState.mTransition nba s x dec σs).stepPool
  rw [show (MacroState.mTransition nba s x dec σs).stepPool
      = (MacroState.mTransition nba s x dec σs).poolSize
        + (MacroState.mTransition nba s x dec σs).totalArity from rfl]
  rw [show (MacroState.mTransition nba s x dec σs).poolSize
      = (MacroState.allRanks nba s x dec σs).length from rfl]
  rw [← base_allRanks_eq nba s x hbuffer dec σs]
  congr 1
  have hraw := rawOffsetNatOf_congr
    (comps := fun i => (RawState.ofMacroState s).finalCompC
      (basePlugin (Q := Q) (Symbol := Symbol)) nba x dec σs i)
    (comps' := (MacroState.mTransition nba s x dec σs).comps)
    (fun i => hcorr.2.2 i) (n := σ.m) le_rfl
  rw [hraw]
  rw [show rawOffsetNatOf (MacroState.mTransition nba s x dec σs).comps σ.m le_rfl
      = (MacroState.mTransition nba s x dec σs).totalArity from by
    simpa [MacroState.totalArity] using
      rawOffsetNatOf_macroState (MacroState.mTransition nba s x dec σs) le_rfl]



end RawState

/-- The generic plugin DPA: proof-carrying states, the generic priority, and
    the plugin's initial raw state. -/
noncomputable def pluginDPA [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    DPA (RawState Q σ) Symbol where
  tr := fun s x => s.finalStep p nba x dec σs
  start := RawState.init p nba σ
  prio := fun s x => s.prio p nba x dec



@[simp] theorem pluginDPA_run_apply [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPA p nba σ dec σs).run w n
      = RawState.run p nba dec σs (RawState.init p nba σ) w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, RawState.run_succ, ih]; rfl


@[simp] theorem pluginDPA_prioSeq [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPA p nba σ dec σs).prioSeq w n
      = (RawState.run p nba dec σs (RawState.init p nba σ) w n).prio p nba (w n) dec := by
  rw [DPA.prioSeq, pluginDPA_run_apply]
  rfl


/-- When every state is managed, the modular transition keeps the buffer empty. -/
@[nolint unusedArguments]
theorem MacroState.mTransition_buffer_eq_empty_of_U_univ [Fintype Q]
    {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (hU : Relocate.U σ = Set.univ) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) :
    (MacroState.mTransition nba s x dec σs).buffer = ∅ := by
  simp [MacroState.mTransition, MacroState.mReloc, MacroState.relocate,
    Relocate.Bcircle, Relocate.W0, hU]


/-- With full responsibility coverage, the modular run keeps its buffer empty. -/
@[nolint unusedArguments]
theorem MacroState.mRun_buffer_eq_empty_of_U_univ [Fintype Q]
    {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (hU : Relocate.U σ = Set.univ)
    (hbuffer : s0.buffer = ∅) (n : ℕ) :
    (MacroState.mRun nba σs dec s0 w n).buffer = ∅ := by
  induction n with
  | zero => simpa using hbuffer
  | succ n ih =>
    rw [MacroState.mRun_succ]
    exact MacroState.mTransition_buffer_eq_empty_of_U_univ nba _ (w n) hU dec σs

/-- Base-plugin run correspondence: with full coverage and an empty initial
    buffer, the proof-carrying plugin run is the abstract modular run. -/
@[nolint unusedArguments]
theorem base_run_eq_ofMacroState [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ)
    (w : ωSequence Symbol) (hbuffer : s.buffer = ∅)
    (hU : Relocate.U σ = Set.univ) (n : ℕ) :
    RawState.run (basePlugin (Q := Q) (Symbol := Symbol)) nba dec σs
        (RawState.ofMacroState s) w n
      = RawState.ofMacroState (MacroState.mRun nba σs dec s w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RawState.run_succ, ih, MacroState.mRun_succ]
    exact RawState.base_finalStep_eq_ofMacroState nba _ (w n)
      (MacroState.mRun_buffer_eq_empty_of_U_univ nba σs dec s w hU hbuffer n)
      hU dec σs


/-- The initial macro-state has one rank per tuple, so its total arity is `σ.m`. -/
@[nolint unusedArguments]
theorem mInit_totalArity {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol) :
    (MacroState.mInit nba σ).totalArity = σ.m := by
  have h : ∀ n (hn : n ≤ σ.m), (MacroState.mInit nba σ).offsetNat n hn = n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [MacroState.offsetNat_succ, ih]
      rfl
  simpa [MacroState.totalArity] using h σ.m le_rfl

/-- Under full responsibility coverage, the base plugin's raw initial state is
    the abstract initial macro-state. -/
@[nolint unusedArguments]
theorem base_init_eq_of_U_univ {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (hU : Relocate.U σ = Set.univ) :
    RawState.init (basePlugin (Q := Q) (Symbol := Symbol)) nba σ
      = RawState.ofMacroState (MacroState.mInit nba σ) := by
  have hU' : (⋃ i, σ.prt i) = Set.univ := by
    simpa [Relocate.U] using hU
  have hbuf : (MacroState.mInit nba σ).buffer = ∅ := by
    simp only [MacroState.mInit]
    rw [hU', Set.sdiff_univ]
  apply eq_of_data
  · rfl
  · change (RawState.init (basePlugin (Q := Q) (Symbol := Symbol)) nba σ).store
      = (MacroState.mInit nba σ).buffer
    rw [hbuf]
    rfl
  · change σ.m + σ.m = (MacroState.mInit nba σ).stepPool
    rw [show (MacroState.mInit nba σ).stepPool
        = σ.m + (MacroState.mInit nba σ).totalArity from rfl,
      mInit_totalArity nba]
  · intro i
    rfl


/-- For the base plugin and a fully covered setup, the generic plugin DPA emits
    exactly the abstract modular priority sequence. -/
theorem pluginDPA_base_prioSeq_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hU : Relocate.U σ = Set.univ) (n : ℕ) :
    (pluginDPA (basePlugin (Q := Q) (Symbol := Symbol)) nba σ dec σs).prioSeq w n
      = (MacroState.mDPA nba σ dec σs).prioSeq w n := by
  have hU' : (⋃ i, σ.prt i) = Set.univ := by simpa [Relocate.U] using hU
  have hbuf : (MacroState.mInit nba σ).buffer = ∅ := by
    simp only [MacroState.mInit]
    rw [hU', Set.sdiff_univ]
  rw [pluginDPA_prioSeq, MacroState.mDPA_prioSeq]
  rw [show RawState.init (basePlugin (Q := Q) (Symbol := Symbol)) nba σ
      = RawState.ofMacroState (MacroState.mInit nba σ) from base_init_eq_of_U_univ nba hU]
  rw [base_run_eq_ofMacroState nba σs dec (MacroState.mInit nba σ) w hbuf hU n]
  exact base_prio_eq nba _ (w n)
    (MacroState.mRun_buffer_eq_empty_of_U_univ nba σs dec (MacroState.mInit nba σ)
      w hU hbuf n) dec


/-- Base-plugin acceptance is exactly acceptance of the abstract modular DPA. -/
theorem pluginDPA_base_accepts_iff [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hU : Relocate.U σ = Set.univ) :
    ωAcceptor.Accepts
        (pluginDPA (basePlugin (Q := Q) (Symbol := Symbol)) nba σ dec σs) w
      ↔ ωAcceptor.Accepts (MacroState.mDPA nba σ dec σs) w := by
  change (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop,
        (pluginDPA (basePlugin (Q := Q) (Symbol := Symbol)) nba σ dec σs).prioSeq w n = e) ∧
      ∀ p < e, ¬ ∃ᶠ n in atTop,
        (pluginDPA (basePlugin (Q := Q) (Symbol := Symbol)) nba σ dec σs).prioSeq w n = p)
    ↔ (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop, (MacroState.mDPA nba σ dec σs).prioSeq w n = e) ∧
      ∀ p < e, ¬ ∃ᶠ n in atTop,
        (MacroState.mDPA nba σ dec σs).prioSeq w n = p)
  have h : (fun n => (pluginDPA (basePlugin (Q := Q) (Symbol := Symbol))
      nba σ dec σs).prioSeq w n)
      = fun n => (MacroState.mDPA nba σ dec σs).prioSeq w n :=
    funext (pluginDPA_base_prioSeq_eq nba σs dec w hU)
  simp only [h]


/-- The rejecting-plugin raw transition is the macro transition on the same
    setup and buffer. -/
theorem rejecting_transition_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    RawState.transition (RawState.ofMacroState s) rejectingPlugin nba x dec σs
      = FinalState.ofMacroState (MacroState.mTransition nba s x dec σs) := by
  apply FinalState.ext
  · simp only [RawState.transition, FinalState.ofMacroState, MacroState.mTransition,
      MacroState.mPool]
    rw [rejecting_allRanks_eq]
  · funext i
    simp only [RawState.transition, FinalState.ofMacroState]
    rw [rejecting_finalComp_eq nba s x dec σs i]
    rfl
  · simpa only [RawState.transition, FinalState.ofMacroState, MacroState.mTransition]
      using rejecting_relocState_store_eq (Q := Q) (Symbol := Symbol) nba s x


/-- The rejecting plugin's proof-carrying final step is the macro transition on
    the same setup and buffer. -/
@[nolint unusedArguments]
theorem rejecting_finalStep_eq_ofMacroState [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (RawState.ofMacroState s).finalStep rejectingPlugin nba x dec σs
      = RawState.ofMacroState (MacroState.mTransition nba s x dec σs) := by
  have htr := rejecting_transition_eq nba s x dec σs
  have hcomps : ∀ i, (RawState.finalCompC (RawState.ofMacroState s)
      rejectingPlugin nba x dec σs i).toPreSlice
      = ((MacroState.mTransition nba s x dec σs).comps i).toPreSlice := by
    intro i
    rw [RawState.finalCompC_toPreSlice]
    have h := congrFun (congrArg FinalState.comps htr) i
    change (((RawState.ofMacroState s).transition rejectingPlugin nba x dec σs).comps i).entries
      = ((MacroState.mTransition nba s x dec σs).comps i).toPreSlice
    rw [h]
    rfl
  apply eq_of_data
  · exact congrArg FinalState.poolSize htr
  · exact congrArg FinalState.store htr
  · change ((RawState.ofMacroState s).allRanks rejectingPlugin nba x dec σs).length
      + rawOffsetNatOf (fun i => (RawState.ofMacroState s).finalCompC
          rejectingPlugin nba x dec σs i) σ.m le_rfl
    = (MacroState.mTransition nba s x dec σs).stepPool
    rw [show (MacroState.mTransition nba s x dec σs).stepPool
        = (MacroState.mTransition nba s x dec σs).poolSize
          + (MacroState.mTransition nba s x dec σs).totalArity from rfl]
    rw [show (MacroState.mTransition nba s x dec σs).poolSize
        = (MacroState.allRanks nba s x dec σs).length from rfl]
    rw [← rejecting_allRanks_eq nba s x dec σs]
    congr 1
    have hraw := rawOffsetNatOf_congr
      (comps := fun i => (RawState.ofMacroState s).finalCompC
        rejectingPlugin nba x dec σs i)
      (comps' := (MacroState.mTransition nba s x dec σs).comps)
      (fun i => hcomps i) (n := σ.m) le_rfl
    rw [hraw]
    rw [show rawOffsetNatOf (MacroState.mTransition nba s x dec σs).comps σ.m le_rfl
        = (MacroState.mTransition nba s x dec σs).totalArity from by
      simpa [MacroState.totalArity] using
        rawOffsetNatOf_macroState (MacroState.mTransition nba s x dec σs) le_rfl]
  · intro i
    exact hcomps i

/-- The rejecting-plugin run is the macro run on the same initial state. -/
@[nolint unusedArguments]
theorem rejecting_run_eq_ofMacroState [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ)
    (w : ωSequence Symbol) (n : ℕ) :
    RawState.run rejectingPlugin nba dec σs (RawState.ofMacroState s) w n
      = RawState.ofMacroState (MacroState.mRun nba σs dec s w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RawState.run_succ, ih, MacroState.mRun_succ]
    exact rejecting_finalStep_eq_ofMacroState nba _ (w n) dec σs


lemma rejecting_prio_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.prio (RawState.ofMacroState s) rejectingPlugin nba x dec
      = MacroState.mPrio nba s x dec := by
  simp only [RawState.prio, MacroState.mPrio]
  rw [rejecting_mK_eq nba s x dec, rejecting_green_eq nba s x dec]

end LeanNbadet.Determinize
