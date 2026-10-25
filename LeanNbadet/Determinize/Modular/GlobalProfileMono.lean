/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.RankProfile
public import LeanNbadet.Determinize.Modular.TerminalRegime
public import LeanNbadet.Determinize.Modular.Settled

/-!
# Global-dense profile monotonicity (M5 Layer 3, soundness)

The modular soundness analysis uses the **global** rank order
(`finalComp.rank = rankShift (allRanks …)`, a total order over all tuples).
This module ports the base profile engine (`Correctness/Soundness/ProfileMono`)
to that scale.  The first bricks collect the rank-order facts of
`rankShift (allRanks)` and `finalComp`.

Thesis references: `opt:250–251` (global rank order), `det:1444–1532` (the
`lem:nba_to_dpa` step analysis).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Soundness MacroState Filter

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*} {σ : ModularSetup Q} [Fintype Q]

/-- **`rankShift` reflects order on present ranks.**  For `r, r'` in `ranks`,
    the shifted indices compare exactly as the raw ranks do. -/
lemma rankShift_lt_iff_of_mem {ranks : List ℕ} {r r' : ℕ}
    (hr : r ∈ ranks) (hr' : r' ∈ ranks) :
    rankShift ranks r < rankShift ranks r' ↔ r < r' := by
  constructor
  · intro h
    by_contra hnot
    rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq
    · exact absurd h (not_lt.mpr (le_of_lt (rankShift_lt_of_lt_of_mem hr' hlt)))
    · subst heq; exact absurd h (lt_irrefl _)
  · intro h
    exact rankShift_lt_of_lt_of_mem hr h

/-- **`finalComp`'s ranks compare as the merged slices' raw ranks.**  On the
    global-dense ranking `rankShift (allRanks …)`, the rank of entry `j` is
    below that of entry `k` iff the underlying merged rank is. -/
lemma finalComp_rank_lt_iff (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) {j k : Fin (finalComp nba s x dec σs i).arity} :
    (finalComp nba s x dec σs i).rank j < (finalComp nba s x dec σs i).rank k ↔
      ((mergedSlices nba s x dec σs i).get j).r
        < ((mergedSlices nba s x dec σs i).get k).r := by
  have hj := mem_allRanks_get nba s x dec σs i j
  have hk := mem_allRanks_get nba s x dec σs i k
  constructor
  · intro h
    rw [Fin.lt_def, finalComp_rank_val, finalComp_rank_val] at h
    exact (rankShift_lt_iff_of_mem hj hk).mp h
  · intro h
    rw [Fin.lt_def, finalComp_rank_val, finalComp_rank_val]
    exact (rankShift_lt_iff_of_mem hj hk).mpr h

/-- **`finalComp`'s ranks are non-decreasing along the merged order** (the
    global ranking preserves the merged-slice order). -/
lemma finalComp_rank_le_iff (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) {j k : Fin (finalComp nba s x dec σs i).arity} :
    (finalComp nba s x dec σs i).rank j ≤ (finalComp nba s x dec σs i).rank k ↔
      ((mergedSlices nba s x dec σs i).get j).r
        ≤ ((mergedSlices nba s x dec σs i).get k).r := by
  constructor
  · intro h
    by_contra hnot
    have hlt : ((mergedSlices nba s x dec σs i).get k).r
        < ((mergedSlices nba s x dec σs i).get j).r := lt_of_not_ge hnot
    exact absurd ((finalComp_rank_lt_iff nba s x dec σs i).mpr hlt) (not_lt.mpr h)
  · intro h
    by_contra hnot
    have hlt : (finalComp nba s x dec σs i).rank k
        < (finalComp nba s x dec σs i).rank j := lt_of_not_ge hnot
    exact absurd ((finalComp_rank_lt_iff nba s x dec σs i).mp hlt) (not_lt.mpr h)

omit [Fintype Q] in
/-- **`rankShift` reflects `≤` on present ranks.** -/
lemma rankShift_le_iff_of_mem {ranks : List ℕ} {r r' : ℕ}
    (hr : r ∈ ranks) (hr' : r' ∈ ranks) :
    rankShift ranks r ≤ rankShift ranks r' ↔ r ≤ r' := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl ((rankShift_lt_iff_of_mem hr hr').mp h)
    · exact Or.inr (rankShift_inj_of_mem hr hr' h)
  · rintro (h | h)
    · exact Or.inl ((rankShift_lt_iff_of_mem hr hr').mpr h)
    · exact Or.inr (by rw [h])



omit [Fintype Q] in
/-- **Global-dense `profileAtGlobal` stabilizes:** given per-step `profileLEk k`
    monotonicity of the global profile from `M` on, its `k`-cut is eventually
    constant (generic `profile_stabilizes` + `profileAtGlobal_hbounded`).  This
    is the global Step 2; it consumes the global Step 1 conclusion. -/
lemma profileAtGlobal_stabilizes (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hstep : ∀ n, M ≤ n →
      profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) :
    ∃ i₀, ∀ n ≥ i₀,
      profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
  obtain ⟨bound, hbounded⟩ :=
    profileAtGlobal_hbounded nba σ σs dec w u i hstart hrun hprt k
  obtain ⟨i₀', hstab⟩ := profile_stabilizes
    (fun t => profileAtGlobal nba σ σs dec w u i hstart hrun hprt (M + t)) k bound
    (fun t => hstep (M + t) (by omega)) (fun t => hbounded (M + t))
  refine ⟨M + i₀', fun n hn => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = M + t := ⟨n - M, by omega⟩
  exact hstab t (by omega)


/-- **`finalComp`'s ranks are below the global pool size** (`rankShift` image
    length). -/
lemma finalComp_rank_lt_pool (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (finalComp nba s x dec σs i).arity) :
    ((finalComp nba s x dec σs i).rank j).val < mPool nba s x dec σs := by
  rw [finalComp_rank_val]
  exact rankShift_lt_length (mem_allRanks_get nba s x dec σs i j)

/-- **`finalComp`'s rank equality reflects merged-rank equality** (the global
    ranking is injective on the merged slice). -/
lemma finalComp_rank_eq_iff (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) {j k : Fin (finalComp nba s x dec σs i).arity} :
    (finalComp nba s x dec σs i).rank j = (finalComp nba s x dec σs i).rank k ↔
      ((mergedSlices nba s x dec σs i).get j).r
        = ((mergedSlices nba s x dec σs i).get k).r := by
  have hj := mem_allRanks_get nba s x dec σs i j
  have hk := mem_allRanks_get nba s x dec σs i k
  constructor
  · intro h
    exact rankShift_inj_of_mem hj hk (by
      rw [← finalComp_rank_val, ← finalComp_rank_val]; exact congrArg Fin.val h)
  · intro h
    apply Fin.ext
    rw [finalComp_rank_val, finalComp_rank_val, h]


/-- **Arity bridge to the base engine:** for a settled tuple, `finalComp` has the
    same arity as the base `normalize (mergeSlice …)`, so the base case engines
    can be instantiated at `c₁ := finalComp.toComponent`. -/
lemma finalComp_arity_eq_normalize (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b) :
    (finalComp nba s x (ambientDec Q) σs i).arity
      = (normalize (mergeSlice ((prune (LeanNbadet.Determinize.step nba
          ((s.comps i).toComponent hpos hne) x) (dec := ambientDec Q)).slice)
          (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono))).length := by
  change (mergedSlices nba s x (ambientDec Q) σs i).length = _
  rw [mergedSlices_eq_map_relabel nba s x (ambientDec Q) σs i hpos hne hsub hSnew hbig
      hlen k hκ hmono, List.length_map, normalize_length]
  rfl


/-- **Set bridge to the base engine:** for a settled tuple, the base
    `hcomp`'s entry `i'` carries the same set as `finalComp`'s (local-dense)
    `RankTuple` entry `Fin.cast har i'` (given the arity equality `har`). -/
lemma hcomp_sets_eq_finalComp_sets (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (har : (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).arity
      = (mergedSlices nba s x (ambientDec Q) σs i).length)
    (i' : Fin (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).arity) :
    (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).sets i'
      = ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).sets
          (Fin.cast har i') := by
  let σl := settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono
  let lm := mergeSlice ((prune (LeanNbadet.Determinize.step nba
    ((s.comps i).toComponent hpos hne) x) (dec := ambientDec Q)).slice) σl
  have hmr : mergedSlices nba s x (ambientDec Q) σs i
      = lm.map (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)) :=
    mergedSlices_eq_map_relabel nba s x (ambientDec Q) σs i hpos hne hsub hSnew hbig
      hlen k hκ hmono
  have hcomp_ar : (hcomp nba ((s.comps i).toComponent hpos hne) x σl).arity = lm.length := by
    rw [hcomp_arity_eq, mergeNormSlice, normalize_length]
    rfl
  have hi' : (i' : ℕ) < lm.length := by rw [← hcomp_ar]; exact i'.isLt
  have hiN : (i' : ℕ) < (normalize lm).length := by rw [normalize_length]; exact hi'
  change ((normalize lm)[(i' : ℕ)]'hiN).s
    = ((mergedSlices nba s x (ambientDec Q) σs i)[(i' : ℕ)]'(Fin.cast har i').isLt).s
  rw [getElem_congr_coll hmr, List.getElem_map, PreEntry.relabel_s,
    normalize_get_s lm (i' : ℕ) hi']


omit [Fintype Q] in
/-- **`get` of a relabelled pre-slice:** if `l' = l.map (relabel φ)`, then
    `l'.get n = relabel φ (l.get n)`. -/
lemma preSlice_get_eq_relabel {Q : Type*} (l l' : PreSlice Q) (φ : ℕ → ℕ)
    (hmr : l' = l.map (PreEntry.relabel φ)) (n : ℕ) (hn' : n < l'.length)
    (hn : n < l.length) :
    l'.get ⟨n, hn'⟩ = PreEntry.relabel φ (l[n]'hn) := by
  rw [List.get_eq_getElem]
  subst hmr
  rw [List.getElem_map]


/-- `Fin`-indexed form of `preSlice_get_eq_relabel`. -/
lemma preSlice_get_eq_relabel_fin {Q : Type*} (l l' : PreSlice Q) (φ : ℕ → ℕ)
    (hmr : l' = l.map (PreEntry.relabel φ)) (n : Fin l'.length) (hn : n.val < l.length) :
    l'.get n = PreEntry.relabel φ (l[n.val]'hn) := by
  rw [List.get_eq_getElem]
  subst hmr
  rw [List.getElem_map]


/-- **`finalComp`'s rank value in terms of the merged-slice raw rank:** given
    `mergedSlices = lm.map (relabel φ)`, the global rank of entry `a` is
    `rankShift (allRanks) (φ (lm[a].r))`. -/
lemma finalComp_rank_val_eq (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {lm : PreSlice Q} {φ : ℕ → ℕ}
    (hmr : mergedSlices nba s x dec σs i = lm.map (PreEntry.relabel φ))
    (a : Fin (finalComp nba s x dec σs i).arity) (ha : (a : ℕ) < lm.length) :
    ((finalComp nba s x dec σs i).rank a).val
      = rankShift (allRanks nba s x dec σs) (φ ((lm[(a : ℕ)]'ha).r)) := by
  rw [finalComp_rank_val]
  congr 1
  rw [preSlice_get_eq_relabel_fin lm (mergedSlices nba s x dec σs i)
    φ hmr a ha]
  simp only [PreEntry.relabel_r]


/-- **`hcomp`'s rank value in terms of the merged raw rank:** `hcomp` ranks are
    exactly `normalize`'s dense ranks, i.e. `rankShift` of the merged `.r` list. -/
lemma hcomp_rank_val_eq (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (step nba c x)).slice t)
    (lm : PreSlice Q) (hlm : lm = mergeSlice (prune (step nba c x)).slice σ)
    (a : Fin (hcomp nba c x σ).arity) (ha : (a : ℕ) < lm.length) :
    ((hcomp nba c x σ).rank a).val
      = rankShift (lm.map (·.r)) ((lm[(a : ℕ)]'ha).r) := by
  subst hlm
  have hnod : ((mergeSlice (prune (step nba c x)).slice σ).map (·.r)).Nodup :=
    mergeSlice_ranks_nodup σ (ranks_injective_of_map_nodup
      (prune_ranks_nodup (step nba c x) (step_ranks_nodup_gen nba c x)))
  rw [hcomp_rank_eq_r]
  change (List.get (normalize (mergeSlice (prune (step nba c x)).slice σ))
      ⟨(a : ℕ), by rw [normalize_length]; exact ha⟩).r
    = rankShift ((mergeSlice (prune (step nba c x)).slice σ).map (·.r))
        (((mergeSlice (prune (step nba c x)).slice σ)[(a : ℕ)]'ha).r)
  rw [List.get_eq_getElem]
  exact (rankShift_map_eq_normalize (mergeSlice (prune (step nba c x)).slice σ)
    hnod (a : ℕ) ha).symm

namespace MacroState

/-- **Parent of `hcomp` vs `finalComp`** (settled tuple, order-only): both rank
    labels are strictly increasing images of the merged-slice rank order, so
    `RankTuple.parent` agrees up to the arity cast. -/
lemma hcomp_finalComp_parent (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (har : (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).arity
      = (finalComp nba s x (ambientDec Q) σs i).arity)
    (i' : Fin (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).arity) :
    (finalComp nba s x (ambientDec Q) σs i).parent (Fin.cast har i')
      = ((hcomp nba ((s.comps i).toComponent hpos hne) x
          (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).parent i').map
        (Fin.cast har) := by
  let σl := settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono
  let lm := mergeSlice ((prune (LeanNbadet.Determinize.step nba
    ((s.comps i).toComponent hpos hne) x) (dec := ambientDec Q)).slice) σl
  let φ : ℕ → ℕ := fun r => if s.poolSize ≤ r then r + s.offset i else r
  have hmr : mergedSlices nba s x (ambientDec Q) σs i = lm.map (PreEntry.relabel φ) :=
    mergedSlices_eq_map_relabel nba s x (ambientDec Q) σs i hpos hne hsub hSnew hbig
      hlen k hκ hmono
  have hcomp_ar : (hcomp nba ((s.comps i).toComponent hpos hne) x σl).arity = lm.length := by
    rw [hcomp_arity_eq, mergeNormSlice, normalize_length]; rfl
  have hnod : (lm.map (·.r)).Nodup :=
    mergeSlice_ranks_nodup σl (ranks_injective_of_map_nodup
      (prune_ranks_nodup (LeanNbadet.Determinize.step nba
        ((s.comps i).toComponent hpos hne) x) (step_ranks_nodup_gen nba _ x)))
  have hmem_lm : ∀ (a : ℕ) (ha : a < lm.length), (lm[a]'ha).r ∈ lm.map (·.r) :=
    fun a ha => List.mem_map.mpr ⟨lm[a]'ha, List.getElem_mem ha, rfl⟩
  have hφmono : ∀ a b, a ∈ lm.map (·.r) → b ∈ lm.map (·.r) → a < b →
      φ a < φ b := by
    intro a b ha hb hab
    exact hmono a (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σl a ha)) b
      (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σl b hb)) hab
  have hmem_all : ∀ a, a ∈ lm.map (·.r) → φ a ∈ allRanks nba s x (ambientDec Q) σs := by
    intro a ha
    obtain ⟨e, he, her⟩ := List.mem_map.mp ha
    rw [allRanks]
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩,
      by rw [hmr]; exact List.mem_map.mpr ⟨PreEntry.relabel φ e,
        List.mem_map.mpr ⟨e, he, rfl⟩, by rw [PreEntry.relabel_r, her]⟩⟩
  have key : ∀ a b : Fin (hcomp nba ((s.comps i).toComponent hpos hne) x σl).arity,
      ((finalComp nba s x (ambientDec Q) σs i).rank (Fin.cast har a)
          < (finalComp nba s x (ambientDec Q) σs i).rank (Fin.cast har b))
        ↔ ((hcomp nba ((s.comps i).toComponent hpos hne) x σl).rank a
          < (hcomp nba ((s.comps i).toComponent hpos hne) x σl).rank b) := by
    intro a b
    have ha : (a : ℕ) < lm.length := by rw [← hcomp_ar]; exact a.isLt
    have hb : (b : ℕ) < lm.length := by rw [← hcomp_ar]; exact b.isLt
    rw [Fin.lt_def, Fin.lt_def]
    have hfa : ((finalComp nba s x (ambientDec Q) σs i).rank (Fin.cast har a)).val
        = rankShift (allRanks nba s x (ambientDec Q) σs) (φ ((lm[(a:ℕ)]'ha).r)) := by
      rw [finalComp_rank_val_eq nba s x (ambientDec Q) σs i hmr (Fin.cast har a)
        (by rw [Fin.val_cast]; exact ha)]
      simp only [Fin.val_cast]
    have hfb : ((finalComp nba s x (ambientDec Q) σs i).rank (Fin.cast har b)).val
        = rankShift (allRanks nba s x (ambientDec Q) σs) (φ ((lm[(b:ℕ)]'hb).r)) := by
      rw [finalComp_rank_val_eq nba s x (ambientDec Q) σs i hmr (Fin.cast har b)
        (by rw [Fin.val_cast]; exact hb)]
      simp only [Fin.val_cast]
    have hha : ((hcomp nba ((s.comps i).toComponent hpos hne) x σl).rank a).val
        = rankShift (lm.map (·.r)) ((lm[(a:ℕ)]'ha).r) :=
      hcomp_rank_val_eq nba _ x σl lm rfl a ha
    have hhb : ((hcomp nba ((s.comps i).toComponent hpos hne) x σl).rank b).val
        = rankShift (lm.map (·.r)) ((lm[(b:ℕ)]'hb).r) :=
      hcomp_rank_val_eq nba _ x σl lm rfl b hb
    rw [hfa, hfb, hha, hhb,
      rankShift_lt_iff_of_mem (hmem_all _ (hmem_lm a ha)) (hmem_all _ (hmem_lm b hb)),
      rankShift_lt_iff_of_mem (hmem_lm a ha) (hmem_lm b hb)]
    constructor
    · intro h
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hba | heq
      · exact absurd h (not_lt.mpr (le_of_lt (hφmono _ _ (hmem_lm b hb) (hmem_lm a ha) hba)))
      · rw [heq] at h; exact absurd h (lt_irrefl _)
    · intro h; exact hφmono _ _ (hmem_lm a ha) (hmem_lm b hb) h
  have hle : ∀ a b : Fin (hcomp nba ((s.comps i).toComponent hpos hne) x σl).arity,
      (finalComp nba s x (ambientDec Q) σs i).rank (Fin.cast har a)
        ≤ (finalComp nba s x (ambientDec Q) σs i).rank (Fin.cast har b)
      ↔ (hcomp nba ((s.comps i).toComponent hpos hne) x σl).rank a
        ≤ (hcomp nba ((s.comps i).toComponent hpos hne) x σl).rank b := by
    intro a b
    have ha : (a : ℕ) < lm.length := by rw [← hcomp_ar]; exact a.isLt
    have hb : (b : ℕ) < lm.length := by rw [← hcomp_ar]; exact b.isLt
    rw [Fin.le_def, Fin.le_def]
    have hfa : ((finalComp nba s x (ambientDec Q) σs i).rank (Fin.cast har a)).val
        = rankShift (allRanks nba s x (ambientDec Q) σs) (φ ((lm[(a:ℕ)]'ha).r)) := by
      rw [finalComp_rank_val_eq nba s x (ambientDec Q) σs i hmr (Fin.cast har a)
        (by rw [Fin.val_cast]; exact ha)]
      simp only [Fin.val_cast]
    have hfb : ((finalComp nba s x (ambientDec Q) σs i).rank (Fin.cast har b)).val
        = rankShift (allRanks nba s x (ambientDec Q) σs) (φ ((lm[(b:ℕ)]'hb).r)) := by
      rw [finalComp_rank_val_eq nba s x (ambientDec Q) σs i hmr (Fin.cast har b)
        (by rw [Fin.val_cast]; exact hb)]
      simp only [Fin.val_cast]
    have hha : ((hcomp nba ((s.comps i).toComponent hpos hne) x σl).rank a).val
        = rankShift (lm.map (·.r)) ((lm[(a:ℕ)]'ha).r) :=
      hcomp_rank_val_eq nba _ x σl lm rfl a ha
    have hhb : ((hcomp nba ((s.comps i).toComponent hpos hne) x σl).rank b).val
        = rankShift (lm.map (·.r)) ((lm[(b:ℕ)]'hb).r) :=
      hcomp_rank_val_eq nba _ x σl lm rfl b hb
    rw [hfa, hfb, hha, hhb,
      rankShift_le_iff_of_mem (hmem_all _ (hmem_lm a ha)) (hmem_all _ (hmem_lm b hb)),
      rankShift_le_iff_of_mem (hmem_lm a ha) (hmem_lm b hb)]
    constructor
    · intro h
      by_contra hnot
      exact absurd h (not_le.mpr (hφmono _ _ (hmem_lm b hb) (hmem_lm a ha) (lt_of_not_ge hnot)))
    · intro h
      rcases lt_or_eq_of_le h with hlt' | heq
      · exact le_of_lt (hφmono _ _ (hmem_lm a ha) (hmem_lm b hb) hlt')
      · rw [heq]
  exact RankTuple.parent_relabel _ _ har key hle i'

end MacroState
/-- A `Nodup` list has at most `r` elements below `r` (`Fin r` injection). -/
lemma length_filter_lt_le {l : List ℕ} (hnod : l.Nodup) (r : ℕ) :
    (l.filter (fun x => decide (x < r))).length ≤ r := by
  let f := l.filter (fun x => decide (x < r))
  have hf_nod : f.Nodup := List.filter_sublist.nodup hnod
  have hinj : Function.Injective
      (fun i : Fin f.length =>
        (⟨f[i], by
          exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2⟩ : Fin r)) := by
    intro i j hij
    have hval : f[i] = f[j] := congrArg Fin.val hij
    exact Fin.ext ((hf_nod.getElem_inj).mp hval)
  have h := Fintype.card_le_of_injective
    (fun i : Fin f.length =>
      (⟨f[i], of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2⟩ : Fin r)) hinj
  simpa [Fintype.card_fin] using h


/-- **`rankShift` never exceeds the raw rank** on a `Nodup` list (the key
    inequality for `hψ_rank`: a dense rank bounds the count of smaller ranks). -/
lemma rankShift_le_self_of_nodup {ranks : List ℕ} (hnod : ranks.Nodup) (r : ℕ) :
    rankShift ranks r ≤ r := by
  unfold rankShift
  exact length_filter_lt_le hnod r

/-- **`allRanks` is duplicate-free.** -/
lemma allRanks_nodup (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (allRanks nba s x dec σs).Nodup := by
  rw [allRanks, List.nodup_flatten]
  constructor
  · intro l hl
    rw [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    exact mergedSlices_ranks_nodup nba s x dec σs i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < σ.m := by simpa using hi
    have hj' : j < σ.m := by simpa using hj
    obtain ⟨ii, rfl⟩ : ∃ ii : Fin σ.m, (ii : ℕ) = i := ⟨⟨i, hi'⟩, rfl⟩
    obtain ⟨jj, rfl⟩ : ∃ jj : Fin σ.m, (jj : ℕ) = j := ⟨⟨j, hj'⟩, rfl⟩
    rw [List.disjoint_left]
    intro r hr_i hr_j
    -- `hr_i : r ∈ (mergedSlices ii).map r`
    have hri : r ∈ ((mergedSlices nba s x dec σs ii).map (·.r)) := by
      simpa only [List.getElem_ofFn] using hr_i
    have hrj : r ∈ ((mergedSlices nba s x dec σs jj).map (·.r)) := by
      simpa only [List.getElem_ofFn] using hr_j
    obtain ⟨ei, hei, heri⟩ := List.mem_map.mp hri
    obtain ⟨ki, hki, hkieq⟩ := List.mem_iff_getElem.mp hei
    obtain ⟨pi, hpi⟩ := merged_rank_mem_reloc nba s x dec σs ii ⟨ki, hki⟩
    obtain ⟨ej, hej, herj⟩ := List.mem_map.mp hrj
    obtain ⟨kj, hkj, hkjeq⟩ := List.mem_iff_getElem.mp hej
    obtain ⟨pj, hpj⟩ := merged_rank_mem_reloc nba s x dec σs jj ⟨kj, hkj⟩
    have hrank_i : (((mReloc nba s x).comps ii).rank pi).val = r := by
      rw [hpi, List.get_eq_getElem, hkieq]; exact heri
    have hrank_j : (((mReloc nba s x).comps jj).rank pj).val = r := by
      rw [hpj, List.get_eq_getElem, hkjeq]; exact herj
    have hne : ii ≠ jj := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    have heq : ((mReloc nba s x).comps ii).rank pi = ((mReloc nba s x).comps jj).rank pj :=
      Fin.ext (hrank_i.trans hrank_j.symm)
    exact (Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint ii jj hne)
      ⟨pi, heq⟩ ⟨pj, rfl⟩)


/-- **A global rank shifted by `allRanks` never exceeds its raw value** (the
    global pool is duplicate-free, so fewer than `r` ranks lie below `r`).  This
    is the core inequality behind `hψ_rank`. -/
lemma rankShift_allRanks_le (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (r : ℕ) :
    rankShift (allRanks nba s x dec σs) r ≤ r :=
  rankShift_le_self_of_nodup (allRanks_nodup nba s x dec σs) r

/-- **The merged slice at the survivor's slot keeps the raw pre rank**: for a
    `< k` position `j`, the merged entry of `rightChild(j)` is the unmerged
    survivor entry, carrying rank `c.rank j`. -/
lemma mergeSlice_survivor_rank (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hkt : k ≤ t) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    ((mergeSlice (prune (step nba c x)).slice σ)[
        (σ.grp ⟨(rc_survives_position nba c x k j hdom hjk).choose,
          (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩ : ℕ)]'(by
      have h1 := σ.grp_le_grpMax
        ⟨(rc_survives_position nba c x k j hdom hjk).choose,
          (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩
      have h2 := mergeSlice_length σ
      omega)).r = (c.rank j : ℕ) := by
  let l : Fin (prune (step nba c x)).slice.length :=
    ⟨(rc_survives_position nba c x k j hdom hjk).choose,
      (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩
  have hlt : ((prune (step nba c x)).slice[l]'l.isLt).r < k := by
    rw [show (prune (step nba c x)).slice[l]'l.isLt
        = (prune (step nba c x)).slice.get l from rfl]
    rw [rc_survivor_rank nba c x k hdom hjk]; exact hjk
  have hentry : (mergeSlice (prune (step nba c x)).slice σ)[(σ.grp l : ℕ)]'(by
      have h1 := σ.grp_le_grpMax l
      have h2 := mergeSlice_length σ
      omega) = mergedEntry (prune (step nba c x)).slice σ
        ⟨σ.grp l, Nat.lt_succ_of_le (σ.grp_le_grpMax l)⟩ :=
    mergeSlice_getElem σ ⟨σ.grp l, Nat.lt_succ_of_le (σ.grp_le_grpMax l)⟩ (by
      have h1 := σ.grp_le_grpMax l
      have h2 := mergeSlice_length σ
      omega)
  have hme : mergedEntry (prune (step nba c x)).slice σ
        ⟨σ.grp l, Nat.lt_succ_of_le (σ.grp_le_grpMax l)⟩
      = (prune (step nba c x)).slice[l]'l.isLt :=
    mergedEntry_of_lt_k (k := k) (K := t) σ hkt l hlt
  rw [hentry, hme]
  rw [show (prune (step nba c x)).slice[l]'l.isLt
      = (prune (step nba c x)).slice.get l from rfl]
  exact rc_survivor_rank nba c x k hdom hjk

/-- **The merged slice at the `hpsi` slot keeps the raw pre rank.** -/
lemma mergeSlice_hpsi_rank (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hkt : k ≤ t) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (hgrp_lt : (hpsi nba c x σ k hdom j).val
      < (mergeSlice (prune (step nba c x)).slice σ).length) :
    ((mergeSlice (prune (step nba c x)).slice σ)[(hpsi nba c x σ k hdom j).val]'hgrp_lt).r
      = (c.rank j : ℕ) := by
  simp only [hpsi_val nba c x σ k hdom hjk]
  exact mergeSlice_survivor_rank nba c x σ k hkt hdom hjk

/-- **Global ψ rank bound (`hψ_rank`).** -/
lemma hpsi_finalComp_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (har : (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).arity
      = (finalComp nba s x (ambientDec Q) σs i).arity)
    (hdom : k ≤ (prune (LeanNbadet.Determinize.step nba
      ((s.comps i).toComponent hpos hne) x)).domRank)
    {j : Fin ((s.comps i).toComponent hpos hne).arity}
    (hjk : (((s.comps i).toComponent hpos hne).rank j : ℕ) < k) :
    ((finalComp nba s x (ambientDec Q) σs i).rank
        (Fin.cast har (hpsi nba ((s.comps i).toComponent hpos hne) x
          (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)
          k hdom j))).val
      ≤ (((s.comps i).toComponent hpos hne).rank j : ℕ) := by
  let σl := settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono
  let c : Component Q s.poolSize := (s.comps i).toComponent hpos hne
  let φ : ℕ → ℕ := fun r => if s.poolSize ≤ r then r + s.offset i else r
  let ps : PreSlice Q := (prune (LeanNbadet.Determinize.step nba c x)).slice
  let lm : PreSlice Q := mergeSlice ps σl
  have hmr : mergedSlices nba s x (ambientDec Q) σs i = lm.map (PreEntry.relabel φ) :=
    mergedSlices_eq_map_relabel nba s x (ambientDec Q) σs i hpos hne hsub hSnew hbig
      hlen k hκ hmono
  have hgrp_lt : (hpsi nba c x σl k hdom j).val < lm.length := by
    rw [hpsi_val nba c x σl k hdom hjk]
    rw [show lm.length = σl.grpMax + 1 from mergeSlice_length σl]
    have h1 := σl.grp_le_grpMax ⟨(rc_survives_position nba c x k j hdom hjk).choose,
      (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩
    omega
  have har2 : (normalize (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σl)).length
      = (finalComp nba s x (ambientDec Q) σs i).arity :=
    (hcomp_arity_eq nba c x σl).symm.trans har
  change ((finalComp nba s x (ambientDec Q) σs i).rank
      (Fin.cast har2 (hpsi nba c x σl k hdom j))).val ≤ (c.rank j : ℕ)
  have hphi_fix : φ (c.rank j : ℕ) = (c.rank j : ℕ) := by
    unfold φ
    rw [ite_eq_right (by have := (c.rank j).isLt; omega)]
  have ha : (Fin.cast har2 (hpsi nba c x σl k hdom j)).val < lm.length := by
    rw [Fin.val_cast]; exact hgrp_lt
  rw [finalComp_rank_val_eq nba s x (ambientDec Q) σs i hmr
    (Fin.cast har2 (hpsi nba c x σl k hdom j)) ha]
  change rankShift (allRanks nba s x (ambientDec Q) σs)
    (φ ((mergeSlice ps σl)[(hpsi nba c x σl k hdom j).val]'hgrp_lt).r) ≤ (c.rank j : ℕ)
  rw [mergeSlice_hpsi_rank nba c x σl k le_rfl hdom hjk hgrp_lt, hphi_fix]
  exact rankShift_allRanks_le nba s x (ambientDec Q) σs _

/-- `hpsi` re-typed at `hcomp.arity`. -/
noncomputable def hpsiH {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (j : Fin c.arity) :
    Fin (hcomp nba c x σ).arity :=
  ⟨(hpsi nba c x σ k hdom j).val, by
    rw [hcomp_arity_eq]
    exact (hpsi nba c x σ k hdom j).isLt⟩

@[simp] lemma hpsiH_val {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (j : Fin c.arity) :
    (hpsiH nba c x σ k hdom j).val = (hpsi nba c x σ k hdom j).val := rfl

/-- **Parent of `hpsiH`** (definitionally `hpsi_parent`). -/
lemma hpsiH_parent {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hkt : k ≤ t) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (c.rank j : ℕ) → v ∈ (prune (step nba c x)).slice.map (·.r))
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r) :
    (hcomp nba c x σ).parent (hpsiH nba c x σ k hdom j)
      = Option.map (hpsiH nba c x σ k hdom) (c.parent j) := by
  exact hpsi_parent nba c x σ k hdom hkt hjk h_val h_inj

/-- **Global ψ parent (`hψ_parent`)**, assembled at the canonical arities. -/
lemma hpsi_finalComp_parent (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (har : (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).arity
      = (finalComp nba s x (ambientDec Q) σs i).arity)
    (hkt : k ≤ k)
    (hdom : k ≤ (prune (LeanNbadet.Determinize.step nba
      ((s.comps i).toComponent hpos hne) x)).domRank)
    {j : Fin ((s.comps i).toComponent hpos hne).arity}
    (hjk : (((s.comps i).toComponent hpos hne).rank j : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (((s.comps i).toComponent hpos hne).rank j : ℕ) →
      v ∈ (((prune (LeanNbadet.Determinize.step nba
        ((s.comps i).toComponent hpos hne) x)).slice).map (·.r)))
    (h_inj : ∀ (a b : ℕ)
      (ha : a < (prune (LeanNbadet.Determinize.step nba
        ((s.comps i).toComponent hpos hne) x)).slice.length)
      (hb : b < (prune (LeanNbadet.Determinize.step nba
        ((s.comps i).toComponent hpos hne) x)).slice.length),
      a ≠ b →
      ((prune (LeanNbadet.Determinize.step nba
        ((s.comps i).toComponent hpos hne) x)).slice[a]'ha).r
        ≠ ((prune (LeanNbadet.Determinize.step nba
          ((s.comps i).toComponent hpos hne) x)).slice[b]'hb).r) :
    (finalComp nba s x (ambientDec Q) σs i).parent
        (Fin.cast har (hpsiH nba ((s.comps i).toComponent hpos hne) x
          (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono) k hdom j))
      = Option.map (fun x' => Fin.cast har (hpsiH nba ((s.comps i).toComponent hpos hne) x
          (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono) k hdom x'))
          (((s.comps i).toComponent hpos hne).parent j) := by
  rw [hcomp_finalComp_parent nba σ s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono har
    (hpsiH nba ((s.comps i).toComponent hpos hne) x
      (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono) k hdom j)]
  rw [hpsiH_parent nba ((s.comps i).toComponent hpos hne) x
    (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono) k hkt hdom hjk
    h_val h_inj]
  simp only [Option.map_map]
  rfl

omit [Fintype Q] in
/-- **`h_parent_stays`** for the global ψ package (generic). -/
lemma h_parent_stays_global {poolSize : ℕ} (c : Component Q poolSize) (k : ℕ) :
    ∀ j : Fin c.arity, (c.rank j : ℕ) < k → ∀ q : Fin c.arity,
      c.parent j = some q → (c.rank q : ℕ) < k :=
  fun j hjk q hq => by have := parent_rank_lt c hq; omega

/-- **`hψ_img` value form** for the global ψ (`Fin.cast har ∘ hpsiH`). -/
lemma hpsiH_finalComp_img (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (har : (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).arity
      = (finalComp nba s x (ambientDec Q) σs i).arity)
    (hdom : k ≤ (prune (LeanNbadet.Determinize.step nba
      ((s.comps i).toComponent hpos hne) x)).domRank)
    {j : Fin ((s.comps i).toComponent hpos hne).arity}
    (hjk : (((s.comps i).toComponent hpos hne).rank j : ℕ) < k) :
    ((Fin.cast har (hpsiH nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono) k hdom j))).val
      = (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono).grp
          ⟨(rc_survives_position nba ((s.comps i).toComponent hpos hne) x k j hdom hjk).choose,
            (rc_survives_position nba ((s.comps i).toComponent hpos hne) x k j hdom
              hjk).choose_spec.choose⟩ := by
  rw [Fin.val_cast, hpsiH_val]
  exact hpsi_val nba ((s.comps i).toComponent hpos hne) x
    (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono) k hdom hjk


/-- **Density fixes a global rank:** if every `v < r` is a present rank and the
    pool is duplicate-free, then `rankShift (allRanks) r = r` (used for the
    `≥ k` seam cases: a group rank `≥ k` stays `≥ k` after the global rerank). -/
lemma rankShift_allRanks_eq_of_density (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) {r : ℕ}
    (hdense : ∀ v : ℕ, v < r → v ∈ allRanks nba s x dec σs) :
    rankShift (allRanks nba s x dec σs) r = r :=
  rankShift_eq_of_density hdense (allRanks_nodup nba s x dec σs)

omit σ in
lemma left_child_lt_k_step_global {poolSize poolSize₁ : ℕ}
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t) (hkt : k ≤ t)
    (h_arity : c₁.arity = (mergeSlice (prune (step nba c x)).slice σ).length)
    (hc1_rank_lt : ∀ (i j : Fin c₁.arity),
      ((mergeSlice (prune (step nba c x)).slice σ).get
          ⟨i.val, by rw [← h_arity]; exact i.isLt⟩).r
        < ((mergeSlice (prune (step nba c x)).slice σ).get
            ⟨j.val, by rw [← h_arity]; exact j.isLt⟩).r →
      c₁.rank i < c₁.rank j)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = mergeSlotMapω (σ)
        (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u_lc : Fin c₁.arity)
    (h_lc_nonempty : (leftChild nba c p x).Nonempty)
    (hslot_lc : u_lc.val = mergeSlotMapω (σ)
      (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length) :
    profileLEk k (rankProfile c₁ u_lc) (rankProfile c p) := by
  have hmg_len : (mergeSlice (prune (step nba c x)).slice σ).length = σ.grpMax + 1 :=
    mergeSlice_length σ
  have hArM : c₁.arity = (mergeSlice (prune (step nba c x)).slice σ).length := h_arity
  have hmg_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup σ h_inj)
  -- the step entries at 2p / 2p+1
  have hp2 : 2 * (p:ℕ) < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hp21 : 2 * (p:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hlc_s : ((step nba c x)[2 * (p:ℕ)]'hp2).s = leftChild nba c p x :=
    congrArg PreEntry.s (step_entry_leftChild nba c x p hp2)
  have hrc_s : ((step nba c x)[2 * (p:ℕ)+1]'hp21).s = rightChild nba c p x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
  -- RC(p) is nonempty (rank p < k ≤ domRank)
  have h_rc_entry_nonempty : (rightChild nba c p x).Nonempty :=
    nonempty_of_rank_lt_domRank (step nba c x) ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
      (rightChild_rank_is_original nba c p x)
      (hp_rank.trans_le hdom)
  have hne_rc : ((step nba c x)[2 * (p:ℕ)+1]'hp21).s.Nonempty := by
    rw [hrc_s]
    exact h_rc_entry_nonempty
  -- the survivor positions = the counts
  obtain ⟨aL, haL, haL_s, haL_cnt⟩ := prune_slice_getElem_of_nonempty (step nba c x)
    (2 * (p:ℕ)) hp2 (by rw [hlc_s]; exact h_lc_nonempty)
  obtain ⟨aR, haR, haR_s, haR_cnt⟩ := prune_slice_getElem_of_nonempty (step nba c x)
    (2 * (p:ℕ)+1) hp21 hne_rc
  have hset_L : ((prune (step nba c x)).slice[aL]'haL).s = leftChild nba c p x :=
    haL_s.trans hlc_s
  have hset_R : ((prune (step nba c x)).slice[aR]'haR).s = rightChild nba c p x :=
    haR_s.trans hrc_s
  -- position adjacency
  have hadj : aR = aL + 1 :=
    lc_rc_survivor_positions_adjacent nba c x p
      h_lc_nonempty h_rc_entry_nonempty aL aR haL haR hset_L hset_R
  -- the RC survivor's exact rank (the anchor for the order step)
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k p hdom hp_rank
  have hidx_eq_ar : idx = aR := prune_slice_set_injective (step nba c x)
    (step_pairwise_disjoint nba c x) idx aR hidx haR
    (by
      have h1 : ((prune (step nba c x)).slice[idx]'hidx).s
          = ((prune (step nba c x)).slice[aR]'haR).s :=
        hs.trans hset_R.symm
      exact h1)
  have hFinEq : (⟨idx, hidx⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aR, haR⟩ :=
    Fin.ext hidx_eq_ar
  have hgetR : ((prune (step nba c x)).slice.get ⟨idx, hidx⟩ : PreEntry Q).r
      = ((prune (step nba c x)).slice[aR]'haR).r := by
    rw [hFinEq, List.get_eq_getElem]
  have hr2 : ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).r = (c.rank p : ℕ) := hr
  have hrank_R : ((prune (step nba c x)).slice[aR]'haR).r = (c.rank p : ℕ) := hgetR.symm.trans hr2
  -- the slot forms (the counts identified with the survivor positions)
  have hcJ : (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      < (prune (step nba c x)).slice.length := haL_cnt ▸ haL
  have hcR : (((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
      < (prune (step nba c x)).slice.length := haR_cnt ▸ haR
  have huJ : mergeSlotMapω σ (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      = σ.grp ⟨aL, haL⟩ :=
    (dite_eq_left hcJ).trans (congrArg σ.grp (Fin.ext haL_cnt.symm))
  have huR : mergeSlotMapω σ (((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
      = σ.grp ⟨aR, haR⟩ :=
    (dite_eq_left hcR).trans (congrArg σ.grp (Fin.ext haR_cnt.symm))
  have hulc_grp : u_lc.val = σ.grp ⟨aL, haL⟩ := hslot_lc.trans huJ
  have hurc_grp : (ψ p).val = σ.grp ⟨aR, haR⟩ := (hψ_img p hp_rank).trans huR
  -- u_lc < ψ p (mono + C1 at the anchor's rank p < k)
  have hanchor : ((prune (step nba c x)).slice[aR]'haR).r < k := by rw [hrank_R]; exact hp_rank
  have haLRa : (aL : ℕ) ≤ aR := by omega
  have hnos : σ.grp ⟨aL, haL⟩ < σ.grp ⟨aR, haR⟩ := by
    have hmono := σ.mono ⟨aL, haL⟩ ⟨aR, haR⟩ haLRa
    by_contra hge
    have heq : σ.grp ⟨aL, haL⟩ = σ.grp ⟨aR, haR⟩ :=
      Nat.le_antisymm hmono (Nat.not_lt.mp hge)
    have hsingle := σ.lt_k_single ⟨aR, haR⟩
      (by have h := hkt; omega : ((prune (step nba c x)).slice[aR]'haR).r
          < t) ⟨aL, haL⟩ heq
    have hsingle' : (aL : ℕ) = aR := hsingle
    omega
  have hulc_urc : u_lc.val < (ψ p).val := by
    rw [hulc_grp, hurc_grp]
    exact hnos
  -- and the reverse at distance one (noSkip)
  have hbnd : aL + 1 < (prune (step nba c x)).slice.length := by omega
  have hstep : σ.grp ⟨aL + 1, hbnd⟩ ≤ σ.grp ⟨aL, haL⟩ + 1 :=
    σ.noSkip ⟨aL, haL⟩ hbnd
  have hFinEq2 : (⟨aL + 1, hbnd⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aR, haR⟩ :=
    Fin.ext hadj.symm
  have hgrpEq : σ.grp ⟨aL + 1, hbnd⟩ = σ.grp ⟨aR, haR⟩ := congrArg σ.grp hFinEq2
  have hle : (ψ p).val ≤ u_lc.val + 1 := by
    rw [hurc_grp, hulc_grp]
    omega
  have hrc_eq : (ψ p).val = u_lc.val + 1 := by omega
  -- merged values: value(ψ p) = rank p (C1 singleton), value(u_lc) ≥ rank p + 1
  have hurcb : (ψ p).val < σ.grpMax + 1 := by
    have h1 := (ψ p).isLt
    have h2 := hArM
    omega
  have hubb : u_lc.val < σ.grpMax + 1 := by
    have h1 := u_lc.isLt
    have h2 := hArM
    omega
  have hme := mergedEntry_of_lt_k σ hkt ⟨aR, haR⟩ hanchor
  have hFinEq3 : (⟨(ψ p).val, hurcb⟩ : Fin (σ.grpMax + 1))
      = ⟨σ.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨aR, haR⟩)⟩ :=
    Fin.ext hurc_grp
  have hval_R : (mergedEntry (prune (step nba c x)).slice σ ⟨(ψ p).val, hurcb⟩).r
      = (c.rank p : ℕ) := by
    calc (mergedEntry (prune (step nba c x)).slice σ ⟨(ψ p).val, hurcb⟩).r
        = (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp ⟨aR, haR⟩,
            Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨aR, haR⟩)⟩).r :=
          congrArg (fun z => (mergedEntry (prune (step nba c x)).slice σ z : PreEntry Q).r) hFinEq3
      _ = ((prune (step nba c x)).slice[aR]'haR).r := by
        have h : (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp ⟨aR, haR⟩,
            Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨aR, haR⟩)⟩).r
            = ((prune (step nba c x)).slice[aR]'haR).r :=
          congrArg (fun e => (e : PreEntry Q).r) hme
        exact h
      _ = (c.rank p : ℕ) := hrank_R
  -- every member of u_lc's group has rank > rank p
  have hmem : ∀ i : Fin (prune (step nba c x)).slice.length, σ.grp i = σ.grp ⟨aL, haL⟩ →
      (c.rank p : ℕ) + 1 ≤ ((prune (step nba c x)).slice[i]'i.isLt).r := by
    intro i hi
    by_cases heq : (i : ℕ) = aL
    · -- i = aL: the LC survivor — fresh (poolSize + p) or consolidated-green
      have hientry : ((prune (step nba c x)).slice[i]'i.isLt).r
          = ((prune (step nba c x)).slice[aL]'haL).r := by
        have hFe : (⟨aL, haL⟩ : Fin (prune (step nba c x)).slice.length) = i := Fin.ext heq.symm
        subst hFe
        rfl
      rw [hientry]
      by_cases hcons : ((prune (step nba c x)).slice[aL]'haL).r = poolSize + (p:ℕ)
      · have hsl : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
        omega
      · have hdomc : (prune (step nba c x)).domRank ≤ ((prune (step nba c x)).slice[aL]'haL).r :=
          consolidated_green_floor (step nba c x) ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
            (leftChild_rank_is_fresh nba c p x) h_lc_nonempty
            (fun e' he' hs' => (congrArg PreEntry.r
              (pairwise_set_entry_eq (step nba c x) (step_pairwise_disjoint nba c x)
                ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ e'
                (leftChild_rank_is_fresh nba c p x) he' h_lc_nonempty hs'.symm)).symm)
            ((prune (step nba c x)).slice[aL]'haL) (List.getElem_mem haL) hset_L hcons
        have h1 := hdom
        omega
    · -- i ≠ aL: rank < k would make i a C1 singleton → i = aL — contra
      by_cases hlt : ((prune (step nba c x)).slice[i]'i.isLt).r < k
      · have hsingle := σ.lt_k_single i (Nat.lt_of_lt_of_le hlt hkt) ⟨aL, haL⟩ hi.symm
        have heq' : aL = (i : ℕ) := hsingle
        omega
      · omega
  have hmem' : ∀ i : Fin (prune (step nba c x)).slice.length,
      σ.grp i = ((⟨u_lc.val, hubb⟩ : Fin (σ.grpMax + 1)) : ℕ) →
      (c.rank p : ℕ) + 1 ≤ ((prune (step nba c x)).slice[i]'i.isLt).r := by
    intro i hi
    exact hmem i (hi.trans hulc_grp)
  have hM1 : (c.rank p : ℕ) + 1
      ≤ (mergedEntry (prune (step nba c x)).slice σ ⟨u_lc.val, hubb⟩).r :=
    mergedEntry_ge_of_members_ge σ ⟨u_lc.val, hubb⟩ ((c.rank p : ℕ) + 1) hmem'
  -- the merged-value order, then the dense-order strictness between the two
  have hval_lt : (mergedEntry (prune (step nba c x)).slice σ ⟨(ψ p).val, hurcb⟩).r
      < (mergedEntry (prune (step nba c x)).slice σ ⟨u_lc.val, hubb⟩).r := by
    rw [hval_R]
    omega
  have hurc_mlen : (ψ p).val < (mergeSlice (prune (step nba c x)).slice σ).length := by omega
  have hulc_mlen : u_lc.val < (mergeSlice (prune (step nba c x)).slice σ).length := by omega
  have h1mg : ((mergeSlice (prune (step nba c x)).slice σ)[(ψ p).val]'hurc_mlen).r
      = (mergedEntry (prune (step nba c x)).slice σ ⟨(ψ p).val, hurcb⟩).r :=
    congrArg (fun e => (e : PreEntry Q).r)
      (mergeSlice_getElem σ ⟨(ψ p).val, hurcb⟩ hurc_mlen)
  have h2mg : ((mergeSlice (prune (step nba c x)).slice σ)[u_lc.val]'hulc_mlen).r
      = (mergedEntry (prune (step nba c x)).slice σ ⟨u_lc.val, hubb⟩).r :=
    congrArg (fun e => (e : PreEntry Q).r)
      (mergeSlice_getElem σ ⟨u_lc.val, hubb⟩ hulc_mlen)
  have hmg_lt : ((mergeSlice (prune (step nba c x)).slice σ)[(ψ p).val]'hurc_mlen).r
      < ((mergeSlice (prune (step nba c x)).slice σ)[u_lc.val]'hulc_mlen).r := by
    rw [h1mg, h2mg]
    exact hval_lt
  have hcmp : (c₁.rank (ψ p) : ℕ) < (c₁.rank u_lc : ℕ) :=
    hc1_rank_lt (ψ p) u_lc (by
      simpa only [List.get_eq_getElem] using hmg_lt)
  -- parent + assemble
  have hmin : ∀ k' : Fin c₁.arity, (u_lc:ℕ) < (k':ℕ) → (k':ℕ) < (ψ p).val →
      (c₁.rank u_lc : ℕ) ≤ (c₁.rank k' : ℕ) := fun k' h1 h2 => by omega
  have h_par_eq : c₁.parent u_lc = some (ψ p) :=
    parent_eq_some c₁ hulc_urc hcmp hmin
  have h_rp_eq : rankProfile c₁ u_lc =
      rankProfile c₁ (ψ p) ++ [(c₁.rank u_lc : ℕ)] :=
    rankProfile_cons_parent c₁ h_par_eq
  have h_app : profileLEk k (rankProfile c₁ (ψ p) ++ [(c₁.rank u_lc : ℕ)])
      (rankProfile c₁ (ψ p)) := by
    rcases Nat.lt_or_ge (c₁.rank u_lc : ℕ) k with hlt_lc | hge_lc
    · exact profileLEk_append_lt hlt_lc
    · exact profileLEk_append_ge hge_lc
  have h_chain : profileLEk k (rankProfile c₁ (ψ p)) (rankProfile c p) :=
    cross_component_profileLEk_chain c c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays k p hp_rank
  rw [h_rp_eq]
  exact profileLEk_trans k h_app h_chain



omit [Fintype Q] in
/-- **`rankShift` is monotone in the raw rank.** -/
lemma rankShift_mono {ranks : List ℕ} {a b : ℕ} (hab : a ≤ b) :
    rankShift ranks a ≤ rankShift ranks b := by
  unfold rankShift
  exact filter_length_mono (fun x hx => by
    rw [decide_eq_true_eq] at hx ⊢; omega) ranks

/-- **Density reflection for `rankShift (allRanks)`:** if all ranks `< k` are
    present, then a shifted rank `< k` forces the raw rank `< k`.  (Used by the
    `≥ k` seam port: `finalComp.rank j < k → merged rank < k`.) -/
lemma rankShift_allRanks_lt_of_lt (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) {k xv : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (h : rankShift (allRanks nba s x dec σs) xv < k) : xv < k := by
  by_contra hnot
  have hk : rankShift (allRanks nba s x dec σs) k = k :=
    rankShift_allRanks_eq_of_density nba s x dec σs hdense
  have hmono : rankShift (allRanks nba s x dec σs) k
      ≤ rankShift (allRanks nba s x dec σs) xv :=
    rankShift_mono (le_of_not_gt hnot)
  omega

/-- **`finalComp`'s rank is `< k` iff the merged rank is `< k`** (under density
    up to `k`). -/
lemma finalComp_rank_lt_k_iff (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (j : Fin (finalComp nba s x dec σs i).arity) :
    ((finalComp nba s x dec σs i).rank j).val < k
      ↔ ((mergedSlices nba s x dec σs i).get j).r < k := by
  rw [finalComp_rank_val]
  constructor
  · intro h
    exact rankShift_allRanks_lt_of_lt nba s x dec σs hdense h
  · intro h
    exact lt_of_le_of_lt (rankShift_allRanks_le nba s x dec σs _) h


/-- **Density lower bound:** if all ranks `< k` are present and `k ≤ x`, then
    `k ≤ rankShift (allRanks) x` (used by the seam `≥ k` cases). -/
lemma rankShift_allRanks_ge_of_ge (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) {k xv : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs) (hx : k ≤ xv) :
    k ≤ rankShift (allRanks nba s x dec σs) xv := by
  have hk : rankShift (allRanks nba s x dec σs) k = k :=
    rankShift_allRanks_eq_of_density nba s x dec σs hdense
  have hmono : rankShift (allRanks nba s x dec σs) k
      ≤ rankShift (allRanks nba s x dec σs) xv := rankShift_mono hx
  omega

/-- **Global merged prelude (seam).** -/
lemma merged_prelude_of_lt_k_global (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x (ambientDec Q) σs)
    (_hquiet : ∀ v : ℕ, v < k →
      v ∈ (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice.map (·.r))
    (j' : Fin (finalComp nba s x (ambientDec Q) σs i).arity)
    (hj'k : ((finalComp nba s x (ambientDec Q) σs i).rank j').val < k) :
    ∃ (l : ℕ) (hl : l < (prune (LeanNbadet.Determinize.step nba
        ((s.comps i).toComponent hpos hne) x)).slice.length),
      (settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono).grp ⟨l, hl⟩
        = (j' : ℕ) ∧
      ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)).slice[l]'hl).r
        < k := by
  classical
  let σl := settledSpec nba s x σs i hpos hne hsub hSnew hbig hlen k hκ hmono
  let ps := (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
    (dec := ambientDec Q)).slice
  let φ : ℕ → ℕ := fun r => if s.poolSize ≤ r then r + s.offset i else r
  have hmr : mergedSlices nba s x (ambientDec Q) σs i
      = (mergeSlice ps σl).map (PreEntry.relabel φ) :=
    mergedSlices_eq_map_relabel nba s x (ambientDec Q) σs i hpos hne hsub hSnew hbig
      hlen k hκ hmono
  have har : (finalComp nba s x (ambientDec Q) σs i).arity = (mergeSlice ps σl).length := by
    rw [show (finalComp nba s x (ambientDec Q) σs i).arity
        = (mergedSlices nba s x (ambientDec Q) σs i).length from rfl, hmr, List.length_map]
  have hj'le : (j' : ℕ) ≤ σl.grpMax := by
    have h1' : (j' : ℕ) < (mergeSlice ps σl).length := har ▸ j'.isLt
    have h4 : (mergeSlice ps σl).length = σl.grpMax + 1 := mergeSlice_length σl
    omega
  obtain ⟨l, hl⟩ := σl.grp_surj (j' : ℕ) hj'le
  refine ⟨l.val, l.isLt, hl, ?_⟩
  by_contra hge'
  have hge'k : k ≤ (ps[l.val]'l.isLt).r := le_of_not_gt hge'
  have hmem : ∀ i' : Fin ps.length, σl.grp i' = σl.grp ⟨l.val, l.isLt⟩ →
      k ≤ (ps[i']'i'.isLt).r := by
    intro i' hi'
    by_contra hlt
    have hlt' : (ps[i']'i'.isLt).r < k := by omega
    have hsingle := σl.lt_k_single i' (Nat.lt_of_lt_of_le hlt' le_rfl)
      ⟨l.val, l.isLt⟩ (hi'.symm)
    have hEq : (⟨l.val, l.isLt⟩ : Fin ps.length) = i' := Fin.ext hsingle
    subst hEq
    exact absurd hge'k (not_le.mpr hlt')
  have hM1 := mergedEntry_ge_of_members_ge σl
    ⟨σl.grp l, by have h1 := σl.grp_le_grpMax l; omega⟩ k hmem
  have hgrp_lt : σl.grp l < (mergeSlice ps σl).length := by
    have h1 := σl.grp_le_grpMax l
    have h2 := mergeSlice_length σl
    omega
  have hn : (j' : ℕ) < (mergeSlice ps σl).length := by rw [hl.symm]; exact hgrp_lt
  have hj'_val : (j' : ℕ) = σl.grp l := hl.symm
  have hmerged : ((mergedSlices nba s x (ambientDec Q) σs i).get j').r
      = φ ((mergeSlice ps σl)[σl.grp l]'hgrp_lt).r := by
    rw [preSlice_get_eq_relabel_fin (mergeSlice ps σl)
      (mergedSlices nba s x (ambientDec Q) σs i) φ hmr j' hn]
    rw [PreEntry.relabel_r]
    congr 1
    have hfe : (⟨j'.val, hn⟩ : Fin (mergeSlice ps σl).length) = ⟨σl.grp l, hgrp_lt⟩ :=
      Fin.ext hj'_val
    have hcon := congrArg (fun i => ((mergeSlice ps σl).get i).r) hfe
    simpa only [List.get_eq_getElem] using hcon
  have hφm : k ≤ φ ((mergeSlice ps σl)[σl.grp l]'hgrp_lt).r := by
    have h := mergeSlice_getElem σl ⟨σl.grp l, Nat.lt_succ_of_le (σl.grp_le_grpMax l)⟩ (by
      rw [mergeSlice_length]; have := σl.grp_le_grpMax l; omega)
    have hr : ((mergeSlice ps σl)[σl.grp l]'hgrp_lt).r
        = (mergedEntry ps σl ⟨σl.grp l, Nat.lt_succ_of_le (σl.grp_le_grpMax l)⟩).r :=
      congrArg PreEntry.r h
    rw [hr]
    have hφmono : (mergedEntry ps σl
        ⟨σl.grp l, Nat.lt_succ_of_le (σl.grp_le_grpMax l)⟩).r
        ≤ φ ((mergedEntry ps σl
          ⟨σl.grp l, Nat.lt_succ_of_le (σl.grp_le_grpMax l)⟩).r) := by
      unfold φ; split <;> omega
    exact le_trans hM1 hφmono
  have hkge : k ≤ ((finalComp nba s x (ambientDec Q) σs i).rank j').val := by
    rw [finalComp_rank_val nba s x (ambientDec Q) σs i j', hmerged]
    exact rankShift_allRanks_ge_of_ge nba s x (ambientDec Q) σs hdense hφm
  exact absurd hkge (not_le.mpr hj'k)

/-- **The modular rank pool is positive after the first step** (the `hpool`
    conjunct of `SettledAt`): a tuple tracking the run is nonempty, so the
    merged slices — and hence the global rank pool `mPool` — are nonempty. -/
lemma mState_poolSize_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) {n : ℕ} (hn : 0 < n) :
    0 < (mState nba σ σs w n).poolSize := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have har : 0 < ((mState nba σ σs w (m + 1)).comps i).arity :=
    mState_comps_arity_pos nba σ σs w u i hstart hrun hprt (m + 1)
  have hlen : 0 < (mergedSlices nba (mState nba σ σs w m) (w m)
      (ambientDec Q) σs i).length := by
    simpa [mState, mRun_succ, mTransition, finalComp] using har
  have hsum : (mState nba σ σs w (m + 1)).poolSize
      = ∑ j : Fin σ.m, (mergedSlices nba (mState nba σ σs w m) (w m)
          (ambientDec Q) σs j).length := by
    change (mTransition nba (mState nba σ σs w m) (w m) (ambientDec Q) σs).poolSize = _
    rw [show (mTransition nba (mState nba σ σs w m) (w m) (ambientDec Q) σs).poolSize
        = (allRanks nba (mState nba σ σs w m) (w m) (ambientDec Q) σs).length from rfl,
      allRanks, List.length_flatten, List.map_ofFn]
    simp only [List.sum_ofFn, Function.comp_apply, List.length_map]
  rw [hsum]
  exact lt_of_lt_of_le hlen
    (Finset.single_le_sum
      (f := fun j : Fin σ.m => (mergedSlices nba (mState nba σ σs w m) (w m)
        (ambientDec Q) σs j).length) (fun j _ => Nat.zero_le _) (Finset.mem_univ i))

/-- **`SettledAt`'s pool conjunct for a tracked run:** after the first step the
    global pool is positive, so `poolSize + offset i` is nonzero. -/
lemma mState_poolSize_add_offset_ne_zero (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) {n : ℕ} (hn : 0 < n) :
    (mState nba σ σs w n).poolSize + (mState nba σ σs w n).offset i ≠ 0 := by
  have h := mState_poolSize_pos nba σ σs w u i hstart hrun hprt hn
  omega

/-- **`SettledAt` at a step from a `Qt`-closed tracked set (tracked run):** for
    `n ≥ 1` the macro-state invariants (positive arity, nonempty sets, positive
    pool) are discharged from the tracked run, leaving only `Qt`-closure. -/
lemma settledAt_of_QtClosed_at (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    {n : ℕ} (hn : 0 < n)
    (hclosed : QtClosedAt nba σ σs (ambientDec Q) w i n) :
    SettledAt nba σ σs (ambientDec Q) w i n := by
  have har := mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n
  exact ⟨har,
    reducedSucc_zero_inter_prt_nonempty nba σ (mState nba σ σs w n) i (w n)
      hclosed har (mState_comps_sets_nonempty nba σ σs w i n hn ⟨0, har⟩) htotal,
    mState_poolSize_add_offset_ne_zero nba σ σs w u i hstart hrun hprt hn⟩

/-- **Eventual `SettledAt` from eventual `Qt`-closure** (the `hsettled` shape):
    once the tracked set is eventually successor-closed within `prt i`, the
    `SettledAt` conjuncts follow after the first step. -/
lemma eventually_settled_of_eventually_QtClosed (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q)
    (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hclosed : ∀ᶠ n in atTop, QtClosedAt nba σ σs (ambientDec Q) w i n) :
    ∀ᶠ n in atTop, SettledAt nba σ σs (ambientDec Q) w i n := by
  have hgt : ∀ᶠ n in atTop, 1 ≤ n := Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩
  exact (hclosed.and hgt).mono (fun n hn =>
    settledAt_of_QtClosed_at nba σ σs w u i hstart hrun hprt htotal (by omega) hn.1)

/-- **`SettledAt` for a successor-live tuple:** if every state in `prt i` has
    some successor that stays in `prt i`, then the leftmost tracked set (which
    lies in `prt i`) has a reduced successor in `prt i`, so `i` is settled at
    every step after the first.  This covers nontrivial SCCs (`sccSetup`), where
    every state has an internal edge, and is weaker than the closed-tuple
    condition `settledAt_of_closed`. -/
lemma settledAt_of_live (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    {n : ℕ} (hn : 0 < n)
    (hlive : ∀ q ∈ σ.prt i, ∃ q', nba.Tr q (w n) q' ∧ q' ∈ σ.prt i) :
    SettledAt nba σ σs (ambientDec Q) w i n := by
  have har := mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n
  refine ⟨har, ?_, mState_poolSize_add_offset_ne_zero nba σ σs w u i hstart hrun hprt hn⟩
  obtain ⟨q, hq⟩ := mState_comps_sets_nonempty nba σ σs w i n hn ⟨0, har⟩
  have hqQt : q ∈ ((mState nba σ σs w n).comps i).Qt :=
    Set.mem_iUnion.mpr ⟨⟨0, har⟩, hq⟩
  have hqprt : q ∈ σ.prt i := (mState nba σ σs w n).tracked_subset i hqQt
  obtain ⟨q', htr, hq'⟩ := hlive q hqprt
  refine ⟨q', ?_, hq'⟩
  change q' ∈ nba.setImage (((mState nba σ σs w n).comps i).sets ⟨0, har⟩) (w n)
      \ nba.setImage (((mState nba σ σs w n).comps i).leftUnion ⟨0, har⟩) (w n)
  refine ⟨LTS.tr_setImage hq htr, ?_⟩
  rw [MComponent.leftUnion_zero ((mState nba σ σs w n).comps i) har]
  intro h
  rw [LTS.mem_setImage] at h
  obtain ⟨r, hr, -⟩ := h
  exact hr

end LeanNbadet.Determinize
