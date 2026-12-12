/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileMono
public import LeanNbadet.Determinize.MergeTransport
public import LeanNbadet.Determinize.Correctness.Soundness.ProfileMono

/-!
# Generic merge/normalize/relabel transport

Transport facts for appending, restricting, relabelling, and normalizing
pre-slices and merged slices. They are independent of the modular regime
analysis and are shared by the base and modular proofs.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

open LeanNbadet.Determinize.Soundness MacroState

attribute [local instance] Classical.propDecidable

/-- `profileLEk` is invariant under replacing the left profile by an equal list
    (stated over variables so the rewrite does not unfold `kcut` on large terms). -/
lemma profileLEk_congr_left {k : ℕ} {a a' b : List ℕ} (h : a = a')
    (hle : profileLEk k a b) : profileLEk k a' b := by
  rw [h] at hle
  exact hle

/-- The modular `reducedSucc` of an `MComponent` is the base `reducedSucc` of its
    local-dense `Component` view (same sets and order). -/
lemma reducedSucc_toComponentLocal (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : MComponent Q poolSize) (hpos : 0 < c.arity) (hne : ∀ j, (c.sets j).Nonempty)
    (p : Fin c.arity) (x : Symbol) :
    MComponent.reducedSucc nba c p x
      = reducedSucc nba (c.toComponentLocal hpos hne) p x := rfl

/-- **`hstep_mono` core brick:** combining `step_profile_mono_spec` (base pipeline
    monotonicity) with the full successor correspondence gives, for a state `q` of
    `p`'s reduced successor, `profileLEk K` of the successor tuple's local-dense
    profile over the predecessor position's local-dense profile. -/
lemma profileLEk_finalComp (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (ks : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) ks
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (hρ : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      localDenseRelabel ((s.comps i).toComponent hpos hne) a
        < localDenseRelabel ((s.comps i).toComponent hpos hne) b)
    (K : ℕ)
    (hdom : K ≤ (prune (LeanNbadet.Determinize.step nba
      ((s.comps i).toComponentLocal hpos hne) x)).domRank)
    (hkt : K ≤ localDenseRelabel ((s.comps i).toComponent hpos hne) ks)
    (hquiet : ∀ v : ℕ, v < K →
      v ∈ (prune (LeanNbadet.Determinize.step nba
        ((s.comps i).toComponentLocal hpos hne) x)).slice.map (·.r))
    (hdensity : ∀ (j : Fin ((s.comps i).toComponentLocal hpos hne).arity),
      (((s.comps i).toComponentLocal hpos hne).rank j : ℕ) < K →
      ∀ v : ℕ, v < (((s.comps i).toComponentLocal hpos hne).rank j : ℕ) →
        v ∈ (prune (LeanNbadet.Determinize.step nba
          ((s.comps i).toComponentLocal hpos hne) x)).slice.map (·.r))
    (hne' : 0 < (prune (LeanNbadet.Determinize.step nba
      ((s.comps i).toComponentLocal hpos hne) x)).slice.length)
    (p : Fin (s.comps i).arity) (q : Q)
    (hmem : q ∈ MComponent.reducedSucc nba (s.comps i) p x)
    (hq_qt : q ∈ (hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocal nba s x σs i hpos hne hsub hSnew hbig hlen ks hκ hmono hρ)).Qt)
    (hq2 : q ∈ ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).Qt) :
    profileLEk K
      (((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2)
      (rankProfile ((s.comps i).toComponentLocal hpos hne) p) := by
  have hmem' : q ∈ reducedSucc nba ((s.comps i).toComponentLocal hpos hne) p x :=
    reducedSucc_toComponentLocal nba (s.comps i) hpos hne p x ▸ hmem
  have hsp := step_profile_mono_spec nba ((s.comps i).toComponentLocal hpos hne) x
    (settledSpecLocal nba s x σs i hpos hne hsub hSnew hbig hlen ks hκ hmono hρ)
    K hdom hkt p q hmem' hq_qt (fun _ => hquiet) hdensity hne'
  have hsp' : profileLEk K
      (((hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocal nba s x σs i hpos hne hsub hSnew hbig hlen ks hκ hmono hρ)
        ).toRankTuple).rankProfileOf q hq_qt)
      (rankProfile ((s.comps i).toComponentLocal hpos hne) p) := by
    simpa only [Soundness.rankProfileOf_eq] using hsp
  have hcr' : ((hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocal nba s x σs i hpos hne hsub hSnew hbig hlen ks hκ hmono hρ)
        ).toRankTuple).rankProfileOf q hq_qt
      = (((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2) :=
    hcomp_toComponentLocal_profile nba s x σs i hpos hne hsub hSnew hbig hlen ks hκ hmono hρ
      q hq_qt hq2
  exact profileLEk_congr_left hcr' hsp'

/-- **The thesis's settled-SCC condition** for the soundness direction: the run
    `u` stays in tuple `i`'s responsibility from `N` on (it has settled in a
    closed SCC `C ⊆ prt i`; `optimizations.tex`, proof of the main theorem). -/
def PrtStable (σ : ModularSetup Q) (u : ℕ → Q) (i : Fin σ.m) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → u n ∈ σ.prt i

/-- A run that is `PrtStable` in tuple `i` from `N` is tracked by tuple `i` from
    `N` on (the first conjunct of `TailSound`). -/
lemma tracked_of_prtStable (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {u : ℕ → Q} {w : ωSequence Symbol} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) {i : Fin σ.m} {N : ℕ}
    (hstable : PrtStable σ u i N) :
    ∀ n, N ≤ n → u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt :=
  fun n hn => (mRun_tracks nba σ σs dec hstart hrun).2 n i (hstable n hn)

/-- **General settled-prune bridge (thesis "relocate cannot worsen the profile"):**
    with `Wᵢ` avoided (`hsub`) but *without* requiring `S_new = ∅`, tuple `i`'s
    pruned slice is the `prune` of the stepped list with the trailing relocated
    set at the fresh rank `poolSize + i`. -/
lemma mPruneOf_slice_general (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ) :
    (mPruneOf nba s x dec i).slice
      = (prune (((mStep nba s x).comps i).toPreSlice
          ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
                (mStep nba s x).poolSize + i⟩]) (dec := dec)).slice := by
  rw [mPruneOf_slice_eq, map_sdiff_eq_self hsub]


/-- **Pruned-slice decomposition with a non-empty `Snew`:** in the general
    terminal regime the relocated `Snew` set is non-empty, so `prune` keeps it as
    the trailing entry.  This is the `Snew ≠ ∅` analogue of
    `mPruneOf_slice_settled` (which needs `hbig`); here the fresh rank is
    `poolSize + i`, so no rank-consolidation hypothesis is required. -/
lemma mPruneOf_slice_general_relabel (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty) :
    (mPruneOf nba s x dec i).slice
      = ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := dec)).slice).map
          (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))
        ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
              (mStep nba s x).poolSize + i⟩] := by
  rw [mPruneOf_slice_general nba s x dec i hsub]
  rw [mStep_comps_eq_relabel nba s x i hpos hne]
  rw [prune_snoc_nonempty_slice
    ((LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
      (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)))
    ⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
      (mStep nba s x).poolSize + i⟩ hneed]
  rw [prune_slice_relabel _ _
    (fun a ha b hb hab =>
      MComponent.step_rank_relabel_lt nba ((s.comps i).toComponent hpos hne) x (s.offset i)
        ha hb hab)]

/-- **Merge with a fresh last group:** if the appended entry forms the new last
    group, the merge is the prefix merge with `e` appended unchanged. -/
lemma mergeSlice_restrict_last {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (hsep : (σ.restrictPrefix hne).grpMax + 1
      = (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ)) :
    mergeSlice (ps ++ [e]) σ = mergeSlice ps (σ.restrictPrefix hne) ++ [e] := by
  obtain ⟨lastEntry, hmerge, hlastEntry⟩ := mergeSlice_restrict σ hne hsep
  rw [hmerge, hlastEntry, mergedEntry_last_eq_e σ hne hsep _ hsep]

/-- **Merge decomposition under relabel + a fresh last group:** the merge of the
    relabeled base slice with a fresh last entry is the relabeled merge of the
    base slice, with the entry appended unchanged. -/
lemma mergeSlice_restrict_unrelabel {base : PreSlice Q} {e : PreEntry Q} {k K : ℕ}
    {φ : ℕ → ℕ} (σg : MergeSpec (base.map (PreEntry.relabel φ) ++ [e]) K)
    (hne : 0 < (base.map (PreEntry.relabel φ)).length)
    (hsep : (σg.restrictPrefix hne).grpMax + 1
      = (σg.grp ⟨(base.map (PreEntry.relabel φ)).length, by simp⟩ : ℕ))
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K) :
    mergeSlice (base.map (PreEntry.relabel φ) ++ [e]) σg
      = (mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono hκ)).map
          (PreEntry.relabel φ) ++ [e] := by
  rw [mergeSlice_restrict_last σg hne hsep]
  congr 1
  exact mergeSlice_unrelabel_map_relabel (σg.restrictPrefix hne) hmono hκ

/-- **`toRankTupleLocal` ranks are `normalize`'s dense ranks:** the local view of
    an `MComponent` has, at each position, the same dense rank that `normalize`
    assigns to its pre-slice. -/
lemma toRankTupleLocal_rank_val_eq_normalize {poolSize : ℕ} (c : MComponent Q poolSize)
    (i : Fin c.arity) :
    ((c.toRankTupleLocal).rank i).val
      = ((normalize c.toPreSlice)[(i : ℕ)]'(by
          rw [normalize_length, MComponent.toPreSlice_length]; exact i.isLt)).r := by
  rw [MComponent.toRankTupleLocal_rank_val]
  have hi : (i : ℕ) < c.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact i.isLt
  have hgi : ((c.rank i).val) = (c.toPreSlice[(i : ℕ)]'hi).r := by
    rw [toPreSlice_getElem]
  rw [hgi]
  exact rankShift_map_eq_normalize c.toPreSlice (toPreSlice_ranks_nodup c) (i : ℕ) hi

/-- **Access to an unchanged lower merged group:** for a group index below the
    appended entry's group, the extended merge's entry equals the prefix merge's
    entry. -/
lemma mergeSlice_getElem_restrict {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (j : Fin ((σ.restrictPrefix hne).grpMax + 1)) (je : Fin (σ.grpMax + 1))
    (hjeval : (je : ℕ) = (j : ℕ))
    (hlt : (j : ℕ) < (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ))
    (hj1 : (je : ℕ) < (mergeSlice (ps ++ [e]) σ).length)
    (hj2 : (j : ℕ) < (mergeSlice ps (σ.restrictPrefix hne)).length) :
    (mergeSlice (ps ++ [e]) σ)[(je : ℕ)]'hj1
      = (mergeSlice ps (σ.restrictPrefix hne))[(j : ℕ)]'hj2 := by
  rw [mergeSlice_getElem σ je hj1, mergeSlice_getElem (σ.restrictPrefix hne) j hj2]
  exact mergedEntry_restrict σ hne j je hjeval hlt

/-- **Set-membership correspondence for the join (case A):** a state of a merged
    group of the extended merge that is *not* in the appended entry `e` comes from
    a prefix index, hence lies in the corresponding restricted-merge group.  This
    holds uniformly (the appended entry only ever *adds* `e.s` to its group). -/
lemma mem_prefix_merge_of_mem_join {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (q : Q) (hqne : q ∉ e.s)
    (j : Fin ((σ.restrictPrefix hne).grpMax + 1)) (je : Fin (σ.grpMax + 1))
    (hjeval : (je : ℕ) = (j : ℕ))
    (hq : q ∈ (mergedEntry (ps ++ [e]) σ je).s) :
    q ∈ (mergedEntry ps (σ.restrictPrefix hne) j).s := by
  obtain ⟨i, hgi, hqi⟩ := (mem_mergedEntry_s σ je q).mp hq
  have hlen : (ps ++ [e]).length = ps.length + 1 := by simp
  by_cases hi : (i : ℕ) < ps.length
  · have hget : ((ps ++ [e])[i]'i.isLt).s = (ps[i.val]'hi).s := by
      congr 1; exact List.getElem_append_left hi
    rw [hget] at hqi
    have hgrp : (σ.restrictPrefix hne).grp ⟨i.val, hi⟩ = (j : ℕ) := by
      have hcast : (Fin.castLE (by rw [hlen]; exact Nat.le_succ _) ⟨i.val, hi⟩)
          = ⟨i.val, i.isLt⟩ := Fin.ext rfl
      have h1 : σ.grp (Fin.castLE (by rw [hlen]; exact Nat.le_succ _) ⟨i.val, hi⟩)
          = (je : ℕ) := by rw [hcast]; exact hgi
      rw [hjeval] at h1
      exact h1
    exact (mem_mergedEntry_s (σ.restrictPrefix hne) j q).mpr ⟨⟨i.val, hi⟩, hgrp, hqi⟩
  · have hiv : (i : ℕ) = ps.length := by
      have hlt : (i : ℕ) < ps.length + 1 := lt_of_lt_of_eq i.isLt hlen
      omega
    have hie : i = ⟨ps.length, by rw [hlen]; omega⟩ := Fin.ext hiv
    have hentry : (ps ++ [e])[i]'i.isLt = e := by
      have h : (ps ++ [e]).get i = e := by
        rw [hie, List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _)]
        simp
      rwa [List.get_eq_getElem] at h
    rw [hentry] at hqi
    exact absurd hqi hqne

/-- **The lower part of the merge is identical:** for a prefix length `n` all of
    whose group indices lie strictly below the appended entry's group, the first
    `n` merged entries agree between the extended and restricted merges. -/
lemma mergeSlice_take_restrict {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length) (n : ℕ)
    (hn : n ≤ (σ.restrictPrefix hne).grpMax + 1)
    (hlt : ∀ j, j < n →
      j < (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ)) :
    (mergeSlice (ps ++ [e]) σ).take n
      = (mergeSlice ps (σ.restrictPrefix hne)).take n := by
  have hmono : (σ.restrictPrefix hne).grpMax ≤ σ.grpMax := by
    have h := σ.mono (Fin.castLE (by simp) (⟨ps.length - 1, by omega⟩ : Fin ps.length))
      (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) (by simp)
    simpa [MergeSpec.grpMax, MergeSpec.restrictPrefix] using h
  apply List.ext_getElem
  · rw [List.length_take, List.length_take, mergeSlice_length, mergeSlice_length]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  · intro i hi1 hi2
    rw [List.getElem_take, List.getElem_take]
    have hn1 : i < n := by rw [List.length_take] at hi1; omega
    have hlen1 : i < (mergeSlice (ps ++ [e]) σ).length := by
      rw [mergeSlice_length]; omega
    have hlen2 : i < (mergeSlice ps (σ.restrictPrefix hne)).length := by
      rw [mergeSlice_length]; omega
    exact mergeSlice_getElem_restrict σ hne ⟨i, by omega⟩ ⟨i, by omega⟩ rfl (hlt i hn1)
      hlen1 hlen2

/-- **General settled spec (non-empty `Snew`):** restrict the merge strategy's
    choice on the *relocated* pruned slice to its base part, then pull it back
    along the rank relabel.  This is the `Snew ≠ ∅` analogue of
    `Modular.settledSpec`, used for the thesis's "relocate cannot worsen the
    profile" reduction. -/
noncomputable def settledSpecGeneral (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (hprefix : 0 < ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).length) :
    MergeSpec ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice) k :=
  (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
    σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
      (mGreen nba s x (ambientDec Q)) hlen
    ).restrictPrefix (by rw [List.length_map]; exact hprefix)).unrelabel hmono hκ

/-- The `settledSpecGeneral`, pulled back along `localDenseRelabel` to the
    local-dense `toComponentLocal` base-step slice. -/
noncomputable def settledSpecLocalGeneral (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (hprefix : 0 < ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).length)
    (hρ : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      localDenseRelabel ((s.comps i).toComponent hpos hne) a
        < localDenseRelabel ((s.comps i).toComponent hpos hne) b) :
    MergeSpec ((prune (LeanNbadet.Determinize.step nba
        ((s.comps i).toComponentLocal hpos hne) x)).slice)
      (localDenseRelabel ((s.comps i).toComponent hpos hne) k) :=
  (prune_slice_relabel_step nba s x i hpos hne).symm ▸
    (settledSpecGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono hprefix).relabel
      (localDenseRelabel ((s.comps i).toComponent hpos hne)) hρ

/-- **Group-gap lemma:** the appended entry's group is either the prefix's top group
    (`hjoin`) or one above it (`hsep`).  Stated for an abstract `MergeSpec` so it
    never forces reduction of a transported spec. -/
lemma grp_last_gap {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (i : Fin (ps ++ [e]).length) (hi : (i : ℕ) = ps.length) :
    (σ.restrictPrefix hne).grpMax ≤ (σ.grp i : ℕ)
    ∧ (σ.grp i : ℕ) ≤ (σ.restrictPrefix hne).grpMax + 1 := by
  have hlen : (ps ++ [e]).length = ps.length + 1 := by simp
  have hle1 : ps.length - 1 < (ps ++ [e]).length := by rw [hlen]; omega
  have hgm : (σ.restrictPrefix hne).grpMax
      = (σ.grp (⟨ps.length - 1, hle1⟩ : Fin (ps ++ [e]).length) : ℕ) := by
    simp only [MergeSpec.grpMax, MergeSpec.restrictPrefix]
    exact congrArg σ.grp (Fin.ext rfl)
  have hsub : (ps.length - 1) + 1 = ps.length := by omega
  constructor
  · rw [hgm]
    exact σ.mono (⟨ps.length - 1, hle1⟩ : Fin (ps ++ [e]).length) i
      (by change ps.length - 1 ≤ (i : ℕ); omega)
  · rw [hgm]
    have hskip := σ.noSkip (⟨ps.length - 1, hle1⟩ : Fin (ps ++ [e]).length)
      (by change ps.length - 1 + 1 < (ps ++ [e]).length; omega)
    have hi' : i = (⟨ps.length, by rw [← hi]; exact i.isLt⟩ : Fin (ps ++ [e]).length) :=
      Fin.ext hi
    rw [hi']
    simpa [hsub] using hskip

/-- **Lower merge prefix in terms of the base merge:** for `n` below the
    appended entry's group, the first `n` entries of the extended merge are the
    relabeled first `n` entries of the base merge with the restricted spec. -/
lemma mergeSlice_take_general {base : PreSlice Q} {e : PreEntry Q} {k K : ℕ} {φ : ℕ → ℕ}
    (σg : MergeSpec (base.map (PreEntry.relabel φ) ++ [e]) K)
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K) (hb : 0 < base.length) (n : ℕ)
    (hn : n ≤ (mergeSlice base
      ((σg.restrictPrefix (by rw [List.length_map]; exact hb)).unrelabel hmono hκ)).length)
    (hlt : ∀ j, j < n → j < (σg.grp
      (⟨(base.map (PreEntry.relabel φ)).length, by simp⟩ :
        Fin ((base.map (PreEntry.relabel φ) ++ [e]).length)))) :
    (mergeSlice (base.map (PreEntry.relabel φ) ++ [e]) σg).take n
      = ((mergeSlice base
          ((σg.restrictPrefix (by rw [List.length_map]; exact hb)).unrelabel hmono hκ)).take
              n).map
        (PreEntry.relabel φ) := by
  have hne : 0 < (base.map (PreEntry.relabel φ)).length := by
    rw [List.length_map]; exact hb
  have hlen1 : (mergeSlice (base.map (PreEntry.relabel φ)) (σg.restrictPrefix hne)).length
      = (mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono hκ)).length := by
    rw [mergeSlice_unrelabel_map_relabel (σg.restrictPrefix hne) hmono hκ, List.length_map]
  have hn' : n ≤ (σg.restrictPrefix hne).grpMax + 1 := by
    rw [← mergeSlice_length (σg.restrictPrefix hne), hlen1]; exact hn
  rw [mergeSlice_take_restrict σg hne n hn' hlt]
  rw [mergeSlice_unrelabel_map_relabel (σg.restrictPrefix hne) hmono hκ]
  rw [← List.map_take]

@[simp] lemma preSliceToRankTuple_arity {ps : PreSlice Q}
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (hinj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (hlt : ∀ i : Fin ps.length, (ps.get i).r < ps.length) :
    (preSliceToRankTuple ps hdj hinj hlt).arity = ps.length := rfl

@[simp] lemma preSliceToRankTuple_sets {ps : PreSlice Q}
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (hinj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (hlt : ∀ i : Fin ps.length, (ps.get i).r < ps.length) (i : Fin ps.length) :
    (preSliceToRankTuple ps hdj hinj hlt).sets i = (ps.get i).s := rfl

@[simp] lemma preSliceToRankTuple_rank_val {ps : PreSlice Q}
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (hinj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (hlt : ∀ i : Fin ps.length, (ps.get i).r < ps.length) (i : Fin ps.length) :
    ((preSliceToRankTuple ps hdj hinj hlt).rank i).val = (ps.get i).r := rfl

/-- `normalize` preserves pairwise disjointness of the sets (first side
    condition of the dense `RankTuple`). -/
lemma normalize_pairwise_disjoint_of (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s := by
  intro i j hij
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  have hi : (i : ℕ) < ps.length := by omega
  have hj : (j : ℕ) < ps.length := by omega
  rw [List.get_eq_getElem, List.get_eq_getElem,
    normalize_get_s ps i.1 hi, normalize_get_s ps j.1 hj]
  refine hdj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij ?_)
  exact Fin.ext (congrArg (fun x : Fin ps.length => (x : ℕ)) h)

/-- `normalize` reranks injectively (second side condition). -/
lemma normalize_rank_ne_of (ps : PreSlice Q) :
    ∀ i j : Fin (normalize ps).length, i ≠ j →
      ((normalize ps).get i).r ≠ ((normalize ps).get j).r := by
  intro i j hij
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  have hi : (i : ℕ) < ps.length := by omega
  have hj : (j : ℕ) < ps.length := by omega
  exact normalize_rank_injective ps i.1 j.1 hi hj (fun h => hij (Fin.ext h))

/-- `normalize`'s ranks stay below the arity (third side condition). -/
lemma normalize_rank_lt_of (ps : PreSlice Q) :
    ∀ i : Fin (normalize ps).length,
      ((normalize ps).get i).r < (normalize ps).length := by
  intro i
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  have hi : (i : ℕ) < ps.length := by omega
  have h := normalize_rank_lt_length ps i.1 hi
  rw [hlen]; exact h

/-- **Dense `RankTuple` of a pre-slice:** `normalize` supplies the rank-side
    side conditions automatically; only disjointness of the input is needed. -/
noncomputable def preSliceToRankTupleNormalize (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    RankTuple Q (normalize ps).length :=
  preSliceToRankTuple (normalize ps)
    (normalize_pairwise_disjoint_of ps hdj)
    (normalize_rank_ne_of ps)
    (normalize_rank_lt_of ps)

/-- Disjointness extends from `ps` to `ps ++ [e]` given `e` is disjoint from all
    of `ps`'s sets. -/
lemma preSlice_append_disjoint {ps : PreSlice Q} {e : PreEntry Q}
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (hdisj : ∀ i : Fin ps.length, Disjoint e.s (ps.get i).s) :
    ∀ i j : Fin (ps ++ [e]).length, i ≠ j →
      Disjoint ((ps ++ [e]).get i).s ((ps ++ [e]).get j).s := by
  intro i j hij
  rw [List.get_eq_getElem, List.get_eq_getElem]
  have hlen : (ps ++ [e]).length = ps.length + 1 := by simp
  by_cases hi : (i : ℕ) < ps.length
  · by_cases hj : (j : ℕ) < ps.length
    · rw [List.getElem_append_left hi, List.getElem_append_left hj]
      exact hdj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by
        have := congrArg (fun x : Fin ps.length => (x : ℕ)) h; simpa using this)))
    · have hjv : (j : ℕ) = ps.length := by omega
      rw [List.getElem_append_left hi, List.getElem_append_right (by omega)]
      rw [List.getElem_singleton (by omega)]
      exact (hdisj ⟨i.1, hi⟩).symm
  · have hiv : (i : ℕ) = ps.length := by omega
    by_cases hj : (j : ℕ) < ps.length
    · rw [List.getElem_append_left hj, List.getElem_append_right (by omega)]
      rw [List.getElem_singleton (by omega)]
      exact hdisj ⟨j.1, hj⟩
    · have hjv : (j : ℕ) = ps.length := by omega
      exact absurd (Fin.ext (by omega)) hij

/-- **Length of a normalized append:** appending a fresh above-all entry adds one
    position to the normalized slice. -/
lemma normalize_append_length_of_lt (ps : PreSlice Q) (e : PreEntry Q)
    (hnodup : (ps.map (·.r)).Nodup) (hbig : ∀ e' ∈ ps, e'.r < e.r) :
    (normalize (ps ++ [e])).length = (normalize ps).length + 1 := by
  rw [normalize_append_of_lt ps e hnodup hbig, List.length_append, List.length_singleton,
    normalize_length]

/-- Rank injectivity gives distinctness of the rank list. -/
lemma nodup_map_ranks_of_inj (ps : PreSlice Q)
    (hinj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r) :
    (ps.map (·.r)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < ps.length := by simpa using hi
  have hj' : j < ps.length := by simpa using hj
  exact hinj ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => by
    have hv : i = j := by
      simpa using congrArg (fun x : Fin ps.length => (x : ℕ)) h
    omega)

/-- `Pairwise Disjoint` on a pre-slice gives the `Fin`-indexed disjointness used
    by the dense `RankTuple` builders. -/
lemma pairwise_disjoint_fin (ps : PreSlice Q)
    (h : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    ∀ a b : Fin ps.length, a ≠ b → Disjoint (ps.get a).s (ps.get b).s := by
  intro a b hab
  rw [List.get_eq_getElem, List.get_eq_getElem]
  rcases Nat.lt_or_gt_of_ne (fun heq => hab (Fin.ext heq)) with hlt | hgt
  · exact List.pairwise_iff_getElem.mp h a.val b.val a.isLt b.isLt hlt
  · exact Disjoint.symm (List.pairwise_iff_getElem.mp h b.val a.val b.isLt a.isLt hgt)

/-- `PreEntry.relabel` preserves the sets, hence pairwise disjointness. -/
lemma pairwise_disjoint_map_relabel (ps : PreSlice Q) (φ : ℕ → ℕ)
    (h : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    (ps.map (PreEntry.relabel φ)).Pairwise (fun a b => Disjoint a.s b.s) := by
  rw [List.pairwise_map]
  simp only [PreEntry.relabel_s]
  exact h

/-- An above-all rank bound on the relabeled entries transfers across a ranks
    subset (e.g. from a list to its pruned slice). -/
lemma hbig_map_relabel_of_map_relabel {ps ps' : PreSlice Q} {φ : ℕ → ℕ} {R : ℕ}
    (hsub : ∀ r ∈ ps.map (·.r), r ∈ ps'.map (·.r))
    (hbig : ∀ e ∈ ps'.map (PreEntry.relabel φ), e.r < R) :
    ∀ e' ∈ ps.map (PreEntry.relabel φ), e'.r < R := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  rw [PreEntry.relabel_r]
  have hr : e.r ∈ ps'.map (·.r) := hsub e.r (List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨x₀, hx₀, hxr⟩ := List.mem_map.mp hr
  have hmem : x₀.relabel φ ∈ ps'.map (PreEntry.relabel φ) :=
    List.mem_map.mpr ⟨x₀, hx₀, rfl⟩
  have h := hbig _ hmem
  rw [PreEntry.relabel_r, hxr] at h
  exact h

/-- The freshly-relocated set `Snew` is disjoint from tuple `i`'s tracked set
    `Qt` (it is defined as the *new* states, outside `Qt`). -/
lemma Snew_subset_compl_Qt {poolSize : ℕ} (σ : ModularSetup Q)
    (comps : Fin σ.m → MComponent Q poolSize) (B : Set Q) (i : Fin σ.m) :
    Relocate.Snew σ comps B i ⊆ ((comps i).Qt)ᶜ := by
  intro q hq
  simp only [Relocate.Snew, Set.mem_sdiff, Set.mem_inter_iff] at hq
  exact hq.2

/-- A merged entry's set is a union of base-entry sets, hence is contained in
    their total union. -/
lemma mergeSlice_get_s_subset_iUnion {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (a : Fin (mergeSlice ps σ).length) :
    ((mergeSlice ps σ).get a).s ⊆ ⋃ i : Fin ps.length, (ps.get i).s := by
  intro q hq
  have ha : a.val < σ.grpMax + 1 := lt_of_lt_of_eq a.isLt (mergeSlice_length σ)
  rw [List.get_eq_getElem, mergeSlice_getElem σ ⟨a.val, ha⟩ a.isLt] at hq
  obtain ⟨im, _, hqim⟩ := (mem_mergedEntry_s σ ⟨a.val, ha⟩ q).mp hq
  exact Set.mem_iUnion.mpr ⟨im, hqim⟩

/-- The relabeled base-slice sets are contained in tuple `i`'s stepped tracked
    set `Qt`: they come from the stepped component's pre-slice (via
    `mStep_comps_eq_relabel`), whose union is `Qt` (`toPreSlice_Qt`). -/
lemma iUnion_baseRelabel_sets_subset_Qt (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty) :
    (⋃ j : Fin (((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := dec)).slice).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))).length,
      ((((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := dec)).slice).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))).get j).s)
      ⊆ ((mStep nba s x).comps i).Qt := by
  intro q hq
  rw [Set.mem_iUnion] at hq
  obtain ⟨j, hj⟩ := hq
  rw [List.get_eq_getElem, List.getElem_map, PreEntry.relabel_s] at hj
  have hjlt : j.val < (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
      hpos hne) x) (dec := dec)).slice.length :=
    lt_of_lt_of_eq j.isLt (List.length_map ..)
  have hq_step : q ∈ ⋃ l : Fin (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
      hpos hne) x).length,
      ((LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).get l).s :=
    prune_slice_entry_s_subset _ ⟨j.val, hjlt⟩ hj
  rw [← toPreSlice_Qt ((mStep nba s x).comps i), mStep_comps_eq_relabel nba s x i hpos hne]
  rw [Set.mem_iUnion] at hq_step ⊢
  obtain ⟨l, hl⟩ := hq_step
  refine ⟨⟨l.val, by rw [List.length_map]; exact l.isLt⟩, ?_⟩
  rw [List.get_eq_getElem, List.getElem_map, PreEntry.relabel_s]
  exact hl

/-- **`hdisj` discharge (case B):** the freshly-relocated `Snew` is disjoint from
    every merged base-relabel set, because each merged set lies in tuple `i`'s
    tracked `Qt` while `Snew` lies outside it. -/
lemma Snew_disjoint_mergeSlice_baseRelabel (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    {K : ℕ} (σr' : MergeSpec (((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))) K)
    (a : Fin (mergeSlice (((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)))
            σr').length) :
    Disjoint (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i)
      ((mergeSlice (((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)))
        σr').get a).s := by
  have hsub : ((mergeSlice (((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))) σr').get
            a).s
      ⊆ ((mStep nba s x).comps i).Qt :=
    Set.Subset.trans (mergeSlice_get_s_subset_iUnion σr' a)
      (iUnion_baseRelabel_sets_subset_Qt nba s x dec i hpos hne)
  have hSnew := Snew_subset_compl_Qt σ (mStep nba s x).comps (nba.setImage s.buffer x) i
  exact Set.disjoint_left.mpr (fun q hqS hqM => hSnew hqS (hsub hqM))

/-- `PreEntry.relabel` by a strictly-on-the-ranks-increasing `φ` preserves rank
    injectivity. -/
lemma relabel_ranks_injective {ps : PreSlice Q} {k : ℕ} {φ : ℕ → ℕ}
    (hnodup : (ps.map (·.r)).Nodup)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b) :
    ∀ (a b : ℕ) (ha : a < (ps.map (PreEntry.relabel φ)).length)
      (hb : b < (ps.map (PreEntry.relabel φ)).length), a ≠ b →
      ((ps.map (PreEntry.relabel φ))[a]'ha).r ≠ ((ps.map (PreEntry.relabel φ))[b]'hb).r := by
  intro a b ha hb hab hcon
  have ha' : a < ps.length := by simpa using ha
  have hb' : b < ps.length := by simpa using hb
  rw [List.getElem_map, List.getElem_map, PreEntry.relabel_r, PreEntry.relabel_r] at hcon
  have hab' : (ps[a]'ha').r ≠ (ps[b]'hb').r :=
    ranks_injective_of_map_nodup hnodup a b ha' hb' hab
  apply hab'
  have hx_mem : (ps[a]'ha').r ∈ k :: ps.map (·.r) :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.getElem_mem ha', rfl⟩)
  have hy_mem : (ps[b]'hb').r ∈ k :: ps.map (·.r) :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.getElem_mem hb', rfl⟩)
  rcases lt_trichotomy ((ps[a]'ha').r) ((ps[b]'hb').r) with h | h | h
  · exact absurd hcon (ne_of_lt (hmono _ hx_mem _ hy_mem h))
  · exact h
  · exact absurd hcon.symm (ne_of_lt (hmono _ hy_mem _ hx_mem h))

/-- A singleton pre-slice's only entry is `e` (at any valid `Fin` index). -/
lemma get_singleton (e : PreEntry Q) (j : Fin ([e] : PreSlice Q).length) : [e].get j = e := by
  have h0 : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  subst h0
  rfl

/-- Appending a fresh above-all entry preserves rank injectivity. -/
lemma ranks_injective_append_of_lt {ps : PreSlice Q} {e : PreEntry Q}
    (hinj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (hbig : ∀ e' ∈ ps, e'.r < e.r) :
    ∀ (a b : ℕ) (ha : a < (ps ++ [e]).length) (hb : b < (ps ++ [e]).length), a ≠ b →
      (((ps ++ [e])[a]'ha).r) ≠ (((ps ++ [e])[b]'hb).r) := by
  intro a b ha hb hab
  have hlen : (ps ++ [e]).length = ps.length + 1 := by simp
  by_cases hla : a < ps.length
  · by_cases hlb : b < ps.length
    · rw [List.getElem_append_left hla, List.getElem_append_left hlb]
      exact hinj a b hla hlb hab
    · have hlb' : b = ps.length := by
        have := hb; rw [hlen] at this; omega
      rw [List.getElem_append_left hla]
      have hbget : (ps ++ [e])[b]'hb = e := by
        have hlb' : b = ps.length := by
          have h2 : b < ps.length + 1 := lt_of_lt_of_eq hb hlen
          omega
        rw [List.getElem_append_right (by omega : ps.length ≤ b)]
        exact get_singleton e ⟨b - ps.length, _⟩
      rw [hbget]
      exact ne_of_lt (hbig (ps[a]'hla) (List.getElem_mem hla))
  · by_cases hlb : b < ps.length
    · have hla' : a = ps.length := by
        have := ha; rw [hlen] at this; omega
      rw [List.getElem_append_left hlb]
      have hag : (ps ++ [e])[a]'ha = e := by
        have hla' : a = ps.length := by
          have h2 : a < ps.length + 1 := lt_of_lt_of_eq ha hlen
          omega
        rw [List.getElem_append_right (by omega : ps.length ≤ a)]
        exact get_singleton e ⟨a - ps.length, _⟩
      rw [hag]
      exact (ne_of_lt (hbig (ps[b]'hlb) (List.getElem_mem hlb))).symm
    · have hla' : a = ps.length := by
        have h2 : a < ps.length + 1 := lt_of_lt_of_eq ha hlen
        omega
      have hlb' : b = ps.length := by
        have h2 : b < ps.length + 1 := lt_of_lt_of_eq hb hlen
        omega
      exact absurd (hla'.trans hlb'.symm) hab

/-- `Nodup` of the rank list gives the `Fin`-indexed rank injectivity. -/
lemma inj_ranks_of_nodup (ps : PreSlice Q) (h : (ps.map (·.r)).Nodup) :
    ∀ a b : Fin ps.length, a ≠ b → (ps.get a).r ≠ (ps.get b).r := by
  intro a b hab heq
  have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
  have heq' : (ps.map (·.r))[a.val]'(by rw [List.length_map]; exact a.isLt)
      = (ps.map (·.r))[b.val]'(by rw [List.length_map]; exact b.isLt) := by
    rw [List.getElem_map, List.getElem_map]
    exact heq
  exact pointwise_ne_of_nodup h a.val b.val
    (by rw [List.length_map]; exact a.isLt) (by rw [List.length_map]; exact b.isLt) hne heq'

@[simp] lemma preSliceToRankTupleNormalize_arity (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    (preSliceToRankTupleNormalize ps hdj).arity = (normalize ps).length := rfl

@[simp] lemma preSliceToRankTupleNormalize_sets (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (i : Fin (normalize ps).length) :
    (preSliceToRankTupleNormalize ps hdj).sets i = ((normalize ps).get i).s := rfl

@[simp] lemma preSliceToRankTupleNormalize_rank_val (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (i : Fin (normalize ps).length) :
    ((preSliceToRankTupleNormalize ps hdj).rank i).val = ((normalize ps).get i).r := rfl

@[simp] lemma Qt_preSliceToRankTupleNormalize (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    (preSliceToRankTupleNormalize ps hdj).Qt
      = ⋃ i : Fin (normalize ps).length, ((normalize ps).get i).s := by
  rw [RankTuple.Qt]
  rfl

/-- A state of the dense `RankTuple` lives in some position's set. -/
lemma exists_sets_of_mem_Qt (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (q : Q) (hq : q ∈ (preSliceToRankTupleNormalize ps hdj).Qt) :
    ∃ i : Fin (normalize ps).length, q ∈ (preSliceToRankTupleNormalize ps hdj).sets i := by
  rw [Qt_preSliceToRankTupleNormalize] at hq
  rw [Set.mem_iUnion] at hq
  obtain ⟨i, hi⟩ := hq
  exact ⟨i, by rwa [preSliceToRankTupleNormalize_sets]⟩

/-- The dense rank of every position is below the normalized arity. -/
lemma rank_val_preSliceToRankTupleNormalize_lt (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (j : Fin (normalize ps).length) :
    ((preSliceToRankTupleNormalize ps hdj).rank j).val < (normalize ps).length := by
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  have hj : (j : ℕ) < ps.length := by omega
  have h := normalize_rank_lt_length ps j.1 hj
  rw [preSliceToRankTupleNormalize_rank_val]
  rw [List.get_eq_getElem]
  omega

/-- `preSliceToRankTupleNormalize` unfolds to the raw `preSliceToRankTuple` of
    the normalized slice (exposing the arithmetic arity for `Fin`-index reasoning). -/
lemma preSliceToRankTupleNormalize_def (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    preSliceToRankTupleNormalize ps hdj
      = preSliceToRankTuple (normalize ps)
          (fun i j hij => by
            have hlen : (normalize ps).length = ps.length := normalize_length ps
            have hi : (i : ℕ) < ps.length := by omega
            have hj : (j : ℕ) < ps.length := by omega
            rw [List.get_eq_getElem, List.get_eq_getElem,
              normalize_get_s ps i.1 hi, normalize_get_s ps j.1 hj]
            refine hdj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij ?_)
            exact Fin.ext (congrArg (fun x : Fin ps.length => (x : ℕ)) h))
          (fun i j hij => by
            have hlen : (normalize ps).length = ps.length := normalize_length ps
            have hi : (i : ℕ) < ps.length := by omega
            have hj : (j : ℕ) < ps.length := by omega
            exact normalize_rank_injective ps i.1 j.1 hi hj (fun h => hij (Fin.ext h)))
          (fun i => by
            have hlen : (normalize ps).length = ps.length := normalize_length ps
            have hi : (i : ℕ) < ps.length := by omega
            have h := normalize_rank_lt_length ps i.1 hi
            rw [hlen]; exact h) := rfl

/-- The `Qt` of a raw `preSliceToRankTuple` is the union of the slice's sets. -/
lemma Qt_preSliceToRankTuple (ps : PreSlice Q)
    (h1 : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h2 : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h3 : ∀ i : Fin ps.length, (ps.get i).r < ps.length) :
    (preSliceToRankTuple ps h1 h2 h3).Qt = ⋃ i : Fin ps.length, (ps.get i).s := by
  rw [RankTuple.Qt]
  rfl

lemma preSliceToRankTuple_profile_append {ps : PreSlice Q} {e : PreEntry Q}
    (h1 : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s)
    (h2 : ∀ i j : Fin (normalize ps).length, i ≠ j →
      ((normalize ps).get i).r ≠ ((normalize ps).get j).r)
    (h3 : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).r < (normalize ps).length)
    (h1' : ∀ i j : Fin (normalize (ps ++ [e])).length, i ≠ j →
      Disjoint ((normalize (ps ++ [e])).get i).s ((normalize (ps ++ [e])).get j).s)
    (h2' : ∀ i j : Fin (normalize (ps ++ [e])).length, i ≠ j →
      ((normalize (ps ++ [e])).get i).r ≠ ((normalize (ps ++ [e])).get j).r)
    (h3' : ∀ i : Fin (normalize (ps ++ [e])).length,
      ((normalize (ps ++ [e])).get i).r < (normalize (ps ++ [e])).length)
    (hinj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (hbig : ∀ e' ∈ ps, e'.r < e.r) (hdisjps : ∀ i : Fin ps.length, Disjoint e.s (ps.get i).s)
    (i : Fin (normalize ps).length) :
    (preSliceToRankTuple (normalize ps) h1 h2 h3).rankProfile i
      = (preSliceToRankTuple (normalize (ps ++ [e])) h1' h2' h3').rankProfile
          (Fin.cast (by
            rw [← normalize_append_length_of_lt ps e (nodup_map_ranks_of_inj ps hinj) hbig];
                rfl)
            (Fin.castSucc i)) := by
  have hnodup := nodup_map_ranks_of_inj ps hinj
  have hlenT := normalize_append_length_of_lt ps e hnodup hbig
  have hnorm : normalize (ps ++ [e]) = normalize ps ++ [⟨e.s, ps.length⟩] :=
    normalize_append_of_lt ps e hnodup hbig
  let T := preSliceToRankTuple (normalize ps) h1 h2 h3
  let E := preSliceToRankTuple (normalize (ps ++ [e])) h1' h2' h3'
  have hTar : T.arity = (normalize ps).length := rfl
  have hEar : E.arity = (normalize (ps ++ [e])).length := rfl
  let r : Fin ((normalize ps).length + 1) := ⟨T.arity, by have h := hTar; omega⟩
  have hdisj' : Disjoint e.s T.Qt := by
    have hQt : T.Qt = ⋃ i : Fin (normalize ps).length, ((normalize ps).get i).s := by
      rw [show T = preSliceToRankTuple (normalize ps) h1 h2 h3 from rfl,
        Qt_preSliceToRankTuple]
    rw [hQt]
    refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
    have hj : (j : ℕ) < ps.length := by have hlen := normalize_length ps; omega
    rw [show ((normalize ps).get j).s = (ps.get ⟨(j : ℕ), hj⟩).s from by
      rw [List.get_eq_getElem, List.get_eq_getElem, normalize_get_s ps j.1 hj]]
    exact hdisjps ⟨(j : ℕ), hj⟩
  have hmax : ∀ j : Fin T.arity, (T.rank j).val < r.val := by
    intro j
    have hjlen : (j : ℕ) < (normalize ps).length := by have := j.2; have h := hTar; omega
    have hval : (T.rank j).val = ((normalize ps)[(j : ℕ)]'hjlen).r :=
      preSliceToRankTuple_rank_val h1 h2 h3 ⟨(j : ℕ), hjlen⟩
    change (T.rank j).val < T.arity
    rw [hval]
    have hlt := normalize_rank_lt_length ps (j : ℕ)
      (by have := hjlen; have hlen := normalize_length ps; omega)
    have hTt : (normalize ps).length = T.arity := hTar.symm
    omega
  have har : E.arity = (T.snoc e.s r hdisj' hmax).arity := by
    rw [hEar, show (T.snoc e.s r hdisj' hmax).arity = T.arity + 1 from rfl, hTar]
    exact hlenT
  have hrank : ∀ j : Fin E.arity,
      (E.rank j).val = ((T.snoc e.s r hdisj' hmax).rank (Fin.cast har j)).val := by
    intro j
    have hjlen : (j : ℕ) < (normalize (ps ++ [e])).length := by
      have := j.2; have h := hEar; omega
    have hval : (E.rank j).val = ((normalize (ps ++ [e]))[(j : ℕ)]'hjlen).r :=
      preSliceToRankTuple_rank_val h1' h2' h3' ⟨(j : ℕ), hjlen⟩
    rw [hval]
    by_cases hj : (j : ℕ) < (normalize ps).length
    · have hjlt : (j : ℕ) < T.arity := by have h := hTar; omega
      have hcast : Fin.cast har j = Fin.castSucc (⟨(j : ℕ), hjlt⟩ : Fin T.arity) := Fin.ext rfl
      rw [hcast, RankTuple.snoc_rank_castSucc, Fin.val_castLE]
      have hval2 : (T.rank ⟨(j : ℕ), hj⟩).val = ((normalize ps)[(j : ℕ)]'hj).r :=
        preSliceToRankTuple_rank_val h1 h2 h3 ⟨(j : ℕ), hj⟩
      rw [show (T.rank ⟨(j : ℕ), hjlt⟩).val = ((normalize ps)[(j : ℕ)]'hj).r from hval2]
      rw [getElem_congr_coll (i := (j : ℕ)) hnorm]
      rw [List.getElem_append_left (by omega)]
    · have hjv : (j : ℕ) = (normalize ps).length := by have := j.isLt; omega
      have hjlt : (j : ℕ) = T.arity := by have h := hTar; omega
      have hcast : Fin.cast har j = Fin.last T.arity := Fin.ext (by simp [hjlt])
      rw [hcast, RankTuple.snoc_rank_last]
      rw [getElem_congr_coll (i := (j : ℕ)) hnorm]
      rw [List.getElem_append_right (by omega), List.getElem_singleton (by omega)]
      have hlen := normalize_length ps
      have h := hTar
      simp only [r]
      omega
  have hsnoc := RankTuple.snoc_rankProfile T e.s r hdisj' hmax (Fin.cast hTar.symm i)
  have hcast := RankTuple.rankProfile_cast_eq E (T.snoc e.s r hdisj' hmax) har hrank
    (Fin.cast hEar.symm (Fin.cast hlenT.symm (Fin.castSucc (Fin.cast hTar.symm i))))
  rw [show (Fin.cast har
        (Fin.cast hEar.symm (Fin.cast hlenT.symm (Fin.castSucc (Fin.cast hTar.symm i)))) :
          Fin (T.snoc e.s r hdisj' hmax).arity)
      = (Fin.castSucc (Fin.cast hTar.symm i) : Fin (T.snoc e.s r hdisj' hmax).arity)
        from Fin.ext rfl] at hcast
  change T.rankProfile (Fin.cast hTar.symm i)
      = E.rankProfile (Fin.cast hEar.symm
          (Fin.cast hlenT.symm (Fin.castSucc (Fin.cast hTar.symm i))))
  rw [← hsnoc, ← hcast]

/-- **Case-(B) profile invariance for the normalized-slice `RankTuple`.** -/
lemma preSliceToRankTupleNormalize_profile_append {ps : PreSlice Q} {e : PreEntry Q}
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (hinj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (hdisj : ∀ i : Fin ps.length, Disjoint e.s (ps.get i).s)
    (hbig : ∀ e' ∈ ps, e'.r < e.r) (i : Fin (normalize ps).length) :
    (preSliceToRankTupleNormalize ps hdj).rankProfile i
      = (preSliceToRankTupleNormalize (ps ++ [e]) (preSlice_append_disjoint hdj
          hdisj)).rankProfile
          (Fin.cast (by
            rw [preSliceToRankTupleNormalize_arity,
              ← normalize_append_length_of_lt ps e (nodup_map_ranks_of_inj ps hinj) hbig])
            (Fin.castSucc i)) := by
  exact preSliceToRankTuple_profile_append _ _ _ _ _ _ hinj hbig hdisj i

/-- **Generic case-B (append-right) profile invariance.** If `m` decomposes as
    `ps ++ [e]` with `e` a fresh above-all entry disjoint from `ps`, then the
    profile of `m` at an old index `idx` (with value `j`) equals the profile of
    `ps` at `j`. The index is transferred by value to keep the statement free of
    dependent casts. -/
lemma profile_append_right_of_eq {m ps : PreSlice Q} {e : PreEntry Q}
    (hdecomp : m = ps ++ [e])
    (hdj_m : ∀ i j : Fin m.length, i ≠ j → Disjoint (m.get i).s (m.get j).s)
    (hdj_ps : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (hinj_ps : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (hdisj : ∀ i : Fin ps.length, Disjoint e.s (ps.get i).s)
    (hbig : ∀ e' ∈ ps, e'.r < e.r)
    (j : Fin (normalize ps).length)
    (idx : Fin (preSliceToRankTupleNormalize m hdj_m).arity)
    (hidx : (idx : ℕ) = (j : ℕ)) :
    (preSliceToRankTupleNormalize m hdj_m).rankProfile idx
      = (preSliceToRankTupleNormalize ps hdj_ps).rankProfile j := by
  subst hdecomp
  have hidx2 : idx = Fin.cast (by
      rw [preSliceToRankTupleNormalize_arity,
        ← normalize_append_length_of_lt ps e (nodup_map_ranks_of_inj ps hinj_ps) hbig])
      (Fin.castSucc j) := Fin.ext hidx
  rw [hidx2]
  exact (preSliceToRankTupleNormalize_profile_append hdj_ps hinj_ps hdisj hbig j).symm

/-- **State-level case-B (append-right) profile invariance.**  For `q` living in
    `ps` below the fresh above-all entry `e`, appending `e` does not change `q`'s
    rank-profile.  State-level form of `profile_append_right_of_eq`. -/
lemma rankProfileOf_append_right {ps : PreSlice Q} {e : PreEntry Q}
    (hdj_ps : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (hinj_ps : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (hdisj : ∀ i : Fin ps.length, Disjoint e.s (ps.get i).s)
    (hbig : ∀ e' ∈ ps, e'.r < e.r)
    (q : Q) (j : Fin (normalize ps).length)
    (hqj : q ∈ (preSliceToRankTupleNormalize ps hdj_ps).sets j)
    (hq_ps : q ∈ (preSliceToRankTupleNormalize ps hdj_ps).Qt)
    (hq_pspe : q ∈ (preSliceToRankTupleNormalize (ps ++ [e])
      (preSlice_append_disjoint hdj_ps hdisj)).Qt) :
    (preSliceToRankTupleNormalize (ps ++ [e])
        (preSlice_append_disjoint hdj_ps hdisj)).rankProfileOf q hq_pspe
      = (preSliceToRankTupleNormalize ps hdj_ps).rankProfileOf q hq_ps := by
  have happ : normalize (ps ++ [e]) = normalize ps ++ [⟨e.s, ps.length⟩] :=
    normalize_append_of_lt ps e (nodup_map_ranks_of_inj ps hinj_ps) hbig
  rw [RankTuple.rankProfileOf_eq_of_mem (preSliceToRankTupleNormalize ps hdj_ps) q hq_ps j hqj]
  have hjlt : (j : ℕ) < (normalize (ps ++ [e])).length := by
    rw [happ, List.length_append, List.length_singleton]
    exact Nat.lt_succ_of_lt j.isLt
  have hget : (normalize (ps ++ [e])).get ⟨j.val, hjlt⟩ = (normalize ps).get j := by
    rw [List.get_eq_getElem, List.get_eq_getElem, getElem_congr_coll happ,
      List.getElem_append_left j.isLt]
  have hqj' : q ∈ (preSliceToRankTupleNormalize (ps ++ [e])
      (preSlice_append_disjoint hdj_ps hdisj)).sets ⟨j.val, hjlt⟩ := by
    rw [preSliceToRankTupleNormalize_sets] at hqj
    change q ∈ ((normalize (ps ++ [e])).get ⟨j.val, hjlt⟩).s
    rw [hget]
    exact hqj
  rw [RankTuple.rankProfileOf_eq_of_mem
    (preSliceToRankTupleNormalize (ps ++ [e]) (preSlice_append_disjoint hdj_ps hdisj))
    q hq_pspe _ hqj']
  exact profile_append_right_of_eq rfl
    (preSlice_append_disjoint hdj_ps hdisj) hdj_ps hinj_ps hdisj hbig j ⟨j.val, hjlt⟩ rfl

/-- Adding a value above an existing `sInf` does not change the `sInf`. -/
lemma sInf_insert_of_le {S : Set ℕ} {m : ℕ} (hS : S.Nonempty) (hle : sInf S ≤ m) :
    sInf (insert m S) = sInf S := by
  rw [csInf_insert (OrderBot.bddBelow S) hS]
  exact Nat.min_eq_right hle

/-- **Lower merged ranks are unchanged by an appended max-rank entry:** for a
    group whose label matches a prefix group, the merged rank is the same. -/
lemma mergedEntry_rank_restrict {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (j : Fin ((σ.restrictPrefix hne).grpMax + 1)) (je : Fin (σ.grpMax + 1))
    (hjeval : (je : ℕ) = (j : ℕ))
    (hbig : ∀ e' ∈ ps, e'.r < e.r) :
    (mergedEntry (ps ++ [e]) σ je).r = (mergedEntry ps (σ.restrictPrefix hne) j).r := by
  have hlen : (ps ++ [e]).length = ps.length + 1 := by simp
  have hle : ps.length ≤ (ps ++ [e]).length := by rw [hlen]; exact Nat.le_succ _
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm, hr⟩ := mergedEntry_rank_mem (σ.restrictPrefix hne) j
    have hi : σ.grp (Fin.castLE hle m) = (je : ℕ) := by
      rw [show σ.grp (Fin.castLE hle m) = (σ.restrictPrefix hne).grp m from rfl,
        hm, ← hjeval]
    have hget : ((ps ++ [e])[Fin.castLE hle m]).r = ps[m].r := by
      congr 1
      exact List.getElem_append_left (by simp)
    calc (mergedEntry (ps ++ [e]) σ je).r
        ≤ ((ps ++ [e])[Fin.castLE hle m]).r :=
          mergedEntry_rank_le_of_grp' σ (Fin.castLE hle m) je hi
      _ = ps[m].r := hget
      _ = (mergedEntry ps (σ.restrictPrefix hne) j).r := hr.symm
  · obtain ⟨i, hi, hr⟩ := mergedEntry_rank_mem σ je
    by_cases hil : (i : ℕ) < ps.length
    · have hi' : (σ.restrictPrefix hne).grp (⟨(i : ℕ), hil⟩ : Fin ps.length) = (j : ℕ) := by
        rw [show (σ.restrictPrefix hne).grp (⟨(i : ℕ), hil⟩ : Fin ps.length) = σ.grp i
          from rfl, hi, ← hjeval]
      have hget : ps[(⟨(i : ℕ), hil⟩ : Fin ps.length)].r = ((ps ++ [e])[i]).r := by
        congr 1
        exact (List.getElem_append_left (by simpa using hil)).symm
      calc (mergedEntry ps (σ.restrictPrefix hne) j).r
          ≤ ps[(⟨(i : ℕ), hil⟩ : Fin ps.length)].r :=
            mergedEntry_rank_le_of_grp' (σ.restrictPrefix hne)
              (⟨(i : ℕ), hil⟩ : Fin ps.length) j hi'
        _ = ((ps ++ [e])[i]).r := hget
        _ = (mergedEntry (ps ++ [e]) σ je).r := hr.symm
    · have hiv : (i : ℕ) = ps.length := by
        have := i.isLt; simp [List.length_append] at this; omega
      have hext : ((ps ++ [e])[i]).r = e.r := by
        change ((ps ++ [e])[(i : ℕ)]'i.isLt).r = e.r
        rw [List.getElem_append_right (by omega), List.getElem_singleton (by omega)]
      obtain ⟨m, _hm, hr'⟩ := mergedEntry_rank_mem (σ.restrictPrefix hne) j
      have hlt : ps[m].r < e.r := hbig _ (List.getElem_mem m.isLt)
      calc (mergedEntry ps (σ.restrictPrefix hne) j).r = ps[m].r := hr'
        _ ≤ e.r := le_of_lt hlt
        _ = ((ps ++ [e])[i]).r := hext.symm
        _ = (mergedEntry (ps ++ [e]) σ je).r := hr.symm

/-- **Case (A) rank-list equality:** if the appended entry joins the top prefix
    group, the merged rank list is unchanged. -/
lemma mergeSlice_ranks_eq_of_join {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (hjoin : (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ)
      = (σ.restrictPrefix hne).grpMax)
    (hbig : ∀ e' ∈ ps, e'.r < e.r) :
    (mergeSlice (ps ++ [e]) σ).map (·.r) = (mergeSlice ps (σ.restrictPrefix hne)).map (·.r) :=
        by
  have hgmax : σ.grpMax = (σ.restrictPrefix hne).grpMax := by
    have h1 : σ.grpMax = (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ) := by
      simp only [MergeSpec.grpMax]
      congr 1
      exact Fin.ext (by simp)
    rw [h1]; exact hjoin
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, mergeSlice_length, mergeSlice_length, hgmax]
  · intro i hi1 hi2
    rw [List.getElem_map, List.getElem_map]
    have hlen1 : i < (mergeSlice (ps ++ [e]) σ).length := by
      rw [List.length_map] at hi1; exact hi1
    have hlen2 : i < (mergeSlice ps (σ.restrictPrefix hne)).length := by
      rw [List.length_map] at hi2; exact hi2
    have hi_lt : i < (σ.restrictPrefix hne).grpMax + 1 := by
      rw [← mergeSlice_length (σ.restrictPrefix hne)]; exact hlen2
    by_cases hlt : i < (σ.restrictPrefix hne).grpMax
    · -- lower group: entry unchanged
      rw [mergeSlice_getElem σ ⟨i, by rw [hgmax]; exact hi_lt⟩ hlen1,
        mergeSlice_getElem (σ.restrictPrefix hne) ⟨i, hi_lt⟩ hlen2]
      exact congrArg PreEntry.r
        (mergedEntry_restrict σ hne ⟨i, hi_lt⟩ ⟨i, by rw [hgmax]; exact hi_lt⟩ rfl
          (by rw [hjoin]; exact hlt))
    · -- top group: rank unchanged
      have hiv : i = (σ.restrictPrefix hne).grpMax := by omega
      rw [mergeSlice_getElem σ ⟨i, by rw [hgmax]; exact hi_lt⟩ hlen1,
        mergeSlice_getElem (σ.restrictPrefix hne) ⟨i, hi_lt⟩ hlen2]
      exact mergedEntry_rank_restrict σ hne ⟨i, hi_lt⟩ ⟨i, by rw [hgmax]; exact hi_lt⟩
        rfl hbig

/-- **`normalize` depends on the rank list only** (for its ranks): if two
    pre-slices have the same distinct rank list, their normalized rank lists
    agree. -/
lemma normalize_map_ranks_congr {a b : PreSlice Q}
    (hnd : (a.map (·.r)).Nodup) (h : a.map (·.r) = b.map (·.r)) :
    (normalize a).map (·.r) = (normalize b).map (·.r) := by
  have hndb : (b.map (·.r)).Nodup := h ▸ hnd
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, normalize_length, normalize_length]
    have := congrArg List.length h
    rwa [List.length_map, List.length_map] at this
  · intro i hi1 hi2
    rw [List.length_map] at hi1 hi2
    have ha : i < a.length := by rw [normalize_length] at hi1; exact hi1
    have hb : i < b.length := by rw [normalize_length] at hi2; exact hi2
    rw [List.getElem_map, List.getElem_map]
    rw [← rankShift_map_eq_normalize a hnd i ha, ← rankShift_map_eq_normalize b hndb i hb]
    have hri : (a[i]'ha).r = (b[i]'hb).r := by
      have hh := getElem_congr_coll (c := a.map (·.r)) (d := b.map (·.r)) (i := i)
        (w := by rw [List.length_map]; exact ha) h
      simpa only [List.getElem_map] using hh
    rw [h, hri]

/-- **Equal rank lists ⇒ equal normalized profiles (raw dense).** -/
lemma preSliceToRankTuple_profile_of_ranks_eq {a b : PreSlice Q}
    (h1 : ∀ i j : Fin (normalize a).length, i ≠ j →
      Disjoint ((normalize a).get i).s ((normalize a).get j).s)
    (h2 : ∀ i j : Fin (normalize a).length, i ≠ j →
      ((normalize a).get i).r ≠ ((normalize a).get j).r)
    (h3 : ∀ i : Fin (normalize a).length, ((normalize a).get i).r < (normalize a).length)
    (h1' : ∀ i j : Fin (normalize b).length, i ≠ j →
      Disjoint ((normalize b).get i).s ((normalize b).get j).s)
    (h2' : ∀ i j : Fin (normalize b).length, i ≠ j →
      ((normalize b).get i).r ≠ ((normalize b).get j).r)
    (h3' : ∀ i : Fin (normalize b).length, ((normalize b).get i).r < (normalize b).length)
    (hnd : (a.map (·.r)).Nodup) (hlen : a.length = b.length)
    (hranks : a.map (·.r) = b.map (·.r)) (i : Fin (normalize a).length) :
    (preSliceToRankTuple (normalize a) h1 h2 h3).rankProfile i
      = (preSliceToRankTuple (normalize b) h1' h2' h3').rankProfile
          (Fin.cast (by
            show (normalize a).length
              = (preSliceToRankTuple (normalize b) h1' h2' h3').arity
            rw [show (preSliceToRankTuple (normalize b) h1' h2' h3').arity
              = (normalize b).length from rfl]
            rw [normalize_length, normalize_length, hlen]) i) := by
  let A := preSliceToRankTuple (normalize a) h1 h2 h3
  let B := preSliceToRankTuple (normalize b) h1' h2' h3'
  have hAar : A.arity = (normalize a).length := rfl
  have hBar : B.arity = (normalize b).length := rfl
  have hranksn : (normalize a).map (·.r) = (normalize b).map (·.r) :=
    normalize_map_ranks_congr hnd hranks
  have har : A.arity = B.arity := by
    calc A.arity = (normalize a).length := hAar
      _ = a.length := normalize_length a
      _ = b.length := hlen
      _ = (normalize b).length := (normalize_length b).symm
      _ = B.arity := hBar.symm
  have hrank : ∀ j : Fin A.arity,
      (A.rank j).val = (B.rank (Fin.cast har j)).val := by
    intro j
    have hja : (j : ℕ) < (normalize a).length := by have h := hAar; have := j.2; omega
    have hjb : ((Fin.cast har j : Fin B.arity) : ℕ) < (normalize b).length := by
      have h := hBar; have := (Fin.cast har j).2; omega
    have hA : (A.rank j).val = ((normalize a).get ⟨(j : ℕ), hja⟩).r :=
      preSliceToRankTuple_rank_val h1 h2 h3 ⟨(j : ℕ), hja⟩
    have hB : (B.rank (Fin.cast har j)).val
        = ((normalize b).get ⟨((Fin.cast har j : Fin B.arity) : ℕ), hjb⟩).r :=
      preSliceToRankTuple_rank_val h1' h2' h3' ⟨((Fin.cast har j : Fin B.arity) : ℕ), hjb⟩
    rw [hA, hB]
    have hh := getElem_congr_coll (c := (normalize a).map (·.r))
      (d := (normalize b).map (·.r)) (i := (j : ℕ))
      (w := by rw [List.length_map]; exact hja) hranksn
    simpa only [List.get_eq_getElem, List.getElem_map, Fin.val_cast,
      List.length_map] using hh
  have hres := RankTuple.rankProfile_cast_eq A B har hrank i
  exact hres

/-- **Equal rank lists ⇒ equal normalized profiles (wrapper form).** -/
lemma preSliceToRankTupleNormalize_profile_of_ranks_eq {a b : PreSlice Q}
    (hdja : ∀ i j : Fin a.length, i ≠ j → Disjoint (a.get i).s (a.get j).s)
    (hdjb : ∀ i j : Fin b.length, i ≠ j → Disjoint (b.get i).s (b.get j).s)
    (hnd : (a.map (·.r)).Nodup) (hlen : a.length = b.length)
    (hranks : a.map (·.r) = b.map (·.r)) (i : Fin (normalize a).length) :
    (preSliceToRankTupleNormalize a hdja).rankProfile i
      = (preSliceToRankTupleNormalize b hdjb).rankProfile
          (Fin.cast (by
            show (normalize a).length
              = (preSliceToRankTupleNormalize b hdjb).arity
            rw [show (preSliceToRankTupleNormalize b hdjb).arity
              = (normalize b).length from preSliceToRankTupleNormalize_arity b hdjb]
            rw [normalize_length, normalize_length, hlen]) i) :=
  preSliceToRankTuple_profile_of_ranks_eq _ _ _ _ _ _ hnd hlen hranks i

/-- **Case (A) merged profile invariance:** if the appended entry joins the top
    prefix group, the merged slices have equal rank lists, hence equal profiles. -/
lemma mergeSlice_profile_of_join {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (hdja : ∀ i j : Fin (mergeSlice (ps ++ [e]) σ).length, i ≠ j →
      Disjoint ((mergeSlice (ps ++ [e]) σ).get i).s ((mergeSlice (ps ++ [e]) σ).get j).s)
    (hdjb : ∀ i j : Fin (mergeSlice ps (σ.restrictPrefix hne)).length, i ≠ j →
      Disjoint ((mergeSlice ps (σ.restrictPrefix hne)).get i).s
        ((mergeSlice ps (σ.restrictPrefix hne)).get j).s)
    (hinj : ∀ (a b : ℕ) (ha : a < (ps ++ [e]).length) (hb : b < (ps ++ [e]).length),
      a ≠ b → ((ps ++ [e])[a]'ha).r ≠ ((ps ++ [e])[b]'hb).r)
    (hjoin : (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ)
      = (σ.restrictPrefix hne).grpMax)
    (hbig : ∀ e' ∈ ps, e'.r < e.r)
    (hlen : (mergeSlice (ps ++ [e]) σ).length
      = (mergeSlice ps (σ.restrictPrefix hne)).length)
    (i : Fin (normalize (mergeSlice (ps ++ [e]) σ)).length) :
    (preSliceToRankTupleNormalize (mergeSlice (ps ++ [e]) σ) hdja).rankProfile i
      = (preSliceToRankTupleNormalize (mergeSlice ps (σ.restrictPrefix hne)) hdjb).rankProfile
          (Fin.cast (by
            show (normalize (mergeSlice (ps ++ [e]) σ)).length
              = (preSliceToRankTupleNormalize (mergeSlice ps (σ.restrictPrefix hne))
                  hdjb).arity
            rw [show (preSliceToRankTupleNormalize (mergeSlice ps (σ.restrictPrefix hne))
                hdjb).arity = (normalize (mergeSlice ps (σ.restrictPrefix hne))).length
              from preSliceToRankTupleNormalize_arity _ _]
            rw [normalize_length, normalize_length, hlen]) i) := by
  have hnd := mergeSlice_ranks_nodup σ hinj
  have hranks := mergeSlice_ranks_eq_of_join σ hne hjoin hbig
  exact preSliceToRankTupleNormalize_profile_of_ranks_eq hdja hdjb hnd hlen hranks i

/-- **State-level case-A (join) profile invariance.**  For `q` a run state (not
    in the appended entry `e`), joining `e` into the top prefix group does not
    change `q`'s rank-profile.  State-level form of `mergeSlice_profile_of_join`,
    via the set-membership correspondence `mem_prefix_merge_of_mem_join`. -/
lemma rankProfileOf_join {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σg : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (hdja : ∀ i j : Fin (mergeSlice (ps ++ [e]) σg).length, i ≠ j →
      Disjoint ((mergeSlice (ps ++ [e]) σg).get i).s ((mergeSlice (ps ++ [e]) σg).get j).s)
    (hdjb : ∀ i j : Fin (mergeSlice ps (σg.restrictPrefix hne)).length, i ≠ j →
      Disjoint ((mergeSlice ps (σg.restrictPrefix hne)).get i).s
        ((mergeSlice ps (σg.restrictPrefix hne)).get j).s)
    (hinj : ∀ (a b : ℕ) (ha : a < (ps ++ [e]).length) (hb : b < (ps ++ [e]).length), a ≠ b →
      ((ps ++ [e])[a]'ha).r ≠ ((ps ++ [e])[b]'hb).r)
    (hjoin : (σg.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ)
      = (σg.restrictPrefix hne).grpMax)
    (hbig : ∀ e' ∈ ps, e'.r < e.r)
    (hlen : (mergeSlice (ps ++ [e]) σg).length = (mergeSlice ps (σg.restrictPrefix hne)).length)
    (q : Q) (hqne : q ∉ e.s)
    (j : Fin (normalize (mergeSlice (ps ++ [e]) σg)).length)
    (hqj : q ∈ (preSliceToRankTupleNormalize (mergeSlice (ps ++ [e]) σg) hdja).sets j)
    (hq_a : q ∈ (preSliceToRankTupleNormalize (mergeSlice (ps ++ [e]) σg) hdja).Qt)
    (hq_b : q ∈ (preSliceToRankTupleNormalize (mergeSlice ps (σg.restrictPrefix hne))
        hdjb).Qt) :
    (preSliceToRankTupleNormalize (mergeSlice (ps ++ [e]) σg) hdja).rankProfileOf q hq_a
      = (preSliceToRankTupleNormalize (mergeSlice ps (σg.restrictPrefix hne))
          hdjb).rankProfileOf
          q hq_b := by
  rw [RankTuple.rankProfileOf_eq_of_mem _ q hq_a j hqj]
  -- `q` also sits at the value-corresponding position of the restricted merge
  have hjM : (j : ℕ) < (mergeSlice (ps ++ [e]) σg).length :=
    lt_of_lt_of_eq j.isLt (normalize_length _)
  have hjp : (j : ℕ) < σg.grpMax + 1 := lt_of_lt_of_eq hjM (mergeSlice_length σg)
  have hgrp : σg.grpMax = (σg.restrictPrefix hne).grpMax := by
    have h1 := mergeSlice_length σg
    have h2 := mergeSlice_length (σg.restrictPrefix hne)
    omega
  have hjp' : (j : ℕ) < (σg.restrictPrefix hne).grpMax + 1 := by omega
  have hqe : q ∈ (mergedEntry (ps ++ [e]) σg ⟨j.val, hjp⟩).s := by
    rw [preSliceToRankTupleNormalize_sets, List.get_eq_getElem, normalize_get_s _ j.val hjM,
      mergeSlice_getElem σg ⟨j.val, hjp⟩ hjM] at hqj
    exact hqj
  have hcor := mem_prefix_merge_of_mem_join σg hne q hqne
    ⟨j.val, hjp'⟩ ⟨j.val, hjp⟩ rfl hqe
  have hjl : (j : ℕ) < (mergeSlice ps (σg.restrictPrefix hne)).length := by
    have h1 := mergeSlice_length (σg.restrictPrefix hne)
    omega
  have hqj' : q ∈ (preSliceToRankTupleNormalize (mergeSlice ps (σg.restrictPrefix hne))
      hdjb).sets
      (Fin.cast (by
        show (normalize (mergeSlice (ps ++ [e]) σg)).length
          = (preSliceToRankTupleNormalize (mergeSlice ps (σg.restrictPrefix hne)) hdjb).arity
        rw [show (preSliceToRankTupleNormalize (mergeSlice ps (σg.restrictPrefix hne))
            hdjb).arity
          = (normalize (mergeSlice ps (σg.restrictPrefix hne))).length
          from preSliceToRankTupleNormalize_arity _ _]
        rw [normalize_length, normalize_length, hlen]) j) := by
    change q ∈ ((normalize (mergeSlice ps (σg.restrictPrefix hne)))[j.val]'
      (lt_of_lt_of_eq hjl (normalize_length _).symm)).s
    rw [normalize_get_s _ j.val hjl, mergeSlice_getElem (σg.restrictPrefix hne) ⟨j.val, hjp'⟩
        hjl]
    exact hcor
  rw [RankTuple.rankProfileOf_eq_of_mem _ q hq_b _ hqj']
  exact mergeSlice_profile_of_join σg hne hdja hdjb hinj hjoin hbig hlen j

/-- `finalComp`'s pre-slice is the merged slice with ranks relabeled by the
    global `rankShift`. -/
lemma finalComp_toPreSlice_eq_map_relabel (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).toPreSlice
      = (mergedSlices nba s x dec σs i).map
          (PreEntry.relabel (fun r => rankShift (allRanks nba s x dec σs) r)) := by
  apply List.ext_getElem
  · rw [MComponent.toPreSlice_length, List.length_map]
    rfl
  · intro n h1 h2
    rw [List.length_map] at h2
    have hn : n < (mergedSlices nba s x dec σs i).length := h2
    simp only [MComponent.toPreSlice, List.getElem_ofFn, List.getElem_map,
      finalComp_rank_val]
    rfl

/-- `toRankTupleLocal` rank value at its own arity, equal to `normalize`'s dense
    rank of the component's pre-slice. -/
lemma toRankTupleLocal_rank_val_eq_normalize' {poolSize : ℕ} (c : MComponent Q poolSize)
    (i : Fin c.toRankTupleLocal.arity) :
    ((c.toRankTupleLocal).rank i).val
      = ((normalize c.toPreSlice)[(i : ℕ)]'(by
          rw [normalize_length, MComponent.toPreSlice_length]
          exact lt_of_lt_of_eq i.2 (MComponent.toRankTupleLocal_arity c))).r := by
  have hi : (i : ℕ) < c.arity := lt_of_lt_of_eq i.2 (MComponent.toRankTupleLocal_arity c)
  have h := toRankTupleLocal_rank_val_eq_normalize c (⟨(i : ℕ), hi⟩ : Fin c.arity)
  have hidx : (⟨(i : ℕ), hi⟩ : Fin c.arity) = i := Fin.ext rfl
  rw [hidx] at h
  exact h

/-- **Step 1 bridge:** the `finalComp` local `RankTuple` profile at a position
    equals the raw normalized pre-slice `RankTuple` profile. -/
lemma toRankTupleLocal_finalComp_profile_eq_raw (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (h1 : ∀ a b : Fin (normalize (finalComp nba s x dec σs i).toPreSlice).length, a ≠ b →
      Disjoint ((normalize (finalComp nba s x dec σs i).toPreSlice).get a).s
        ((normalize (finalComp nba s x dec σs i).toPreSlice).get b).s)
    (h2 : ∀ a b : Fin (normalize (finalComp nba s x dec σs i).toPreSlice).length, a ≠ b →
      ((normalize (finalComp nba s x dec σs i).toPreSlice).get a).r
        ≠ ((normalize (finalComp nba s x dec σs i).toPreSlice).get b).r)
    (h3 : ∀ a : Fin (normalize (finalComp nba s x dec σs i).toPreSlice).length,
      ((normalize (finalComp nba s x dec σs i).toPreSlice).get a).r
        < (normalize (finalComp nba s x dec σs i).toPreSlice).length)
    (l : Fin ((finalComp nba s x dec σs i).toRankTupleLocal).arity) :
    ((finalComp nba s x dec σs i).toRankTupleLocal).rankProfile l
      = (preSliceToRankTuple (normalize (finalComp nba s x dec σs i).toPreSlice)
          h1 h2 h3).rankProfile
          (Fin.cast (by
            rw [preSliceToRankTuple_arity, normalize_length, MComponent.toPreSlice_length,
              MComponent.toRankTupleLocal_arity]) l) := by
  have hAar : ((finalComp nba s x dec σs i).toRankTupleLocal).arity
      = (normalize (finalComp nba s x dec σs i).toPreSlice).length := by
    calc ((finalComp nba s x dec σs i).toRankTupleLocal).arity
        = (finalComp nba s x dec σs i).arity := MComponent.toRankTupleLocal_arity _
      _ = (finalComp nba s x dec σs i).toPreSlice.length :=
          (MComponent.toPreSlice_length _).symm
      _ = (normalize (finalComp nba s x dec σs i).toPreSlice).length := (normalize_length
          _).symm
  have har : ((finalComp nba s x dec σs i).toRankTupleLocal).arity
      = (preSliceToRankTuple (normalize (finalComp nba s x dec σs i).toPreSlice) h1 h2
          h3).arity :=
    hAar.trans (preSliceToRankTuple_arity h1 h2 h3).symm
  have hrank : ∀ j : Fin ((finalComp nba s x dec σs i).toRankTupleLocal).arity,
      (((finalComp nba s x dec σs i).toRankTupleLocal).rank j).val
        = ((preSliceToRankTuple (normalize (finalComp nba s x dec σs i).toPreSlice)
            h1 h2 h3).rank (Fin.cast har j)).val := by
    intro j
    have hA := toRankTupleLocal_rank_val_eq_normalize' (finalComp nba s x dec σs i) j
    have hB := preSliceToRankTuple_rank_val h1 h2 h3 (Fin.cast har j)
    calc (((finalComp nba s x dec σs i).toRankTupleLocal).rank j).val
        = ((normalize (finalComp nba s x dec σs i).toPreSlice)[(j : ℕ)]'_).r := hA
      _ = ((normalize (finalComp nba s x dec σs i).toPreSlice).get (Fin.cast har j)).r := by
          rw [List.get_eq_getElem]
          congr 1
      _ = ((preSliceToRankTuple (normalize (finalComp nba s x dec σs i).toPreSlice)
            h1 h2 h3).rank (Fin.cast har j)).val := hB.symm
  exact RankTuple.rankProfile_cast_eq ((finalComp nba s x dec σs i).toRankTupleLocal)
    (preSliceToRankTuple (normalize (finalComp nba s x dec σs i).toPreSlice) h1 h2 h3)
    har hrank l

/-- `preSliceToRankTuple` respects equality of the underlying pre-slice. -/
lemma preSliceToRankTuple_heq {a b : PreSlice Q} (h : a = b)
    (h1 : ∀ i j : Fin a.length, i ≠ j → Disjoint (a.get i).s (a.get j).s)
    (h2 : ∀ i j : Fin a.length, i ≠ j → (a.get i).r ≠ (a.get j).r)
    (h3 : ∀ i : Fin a.length, (a.get i).r < a.length)
    (h1' : ∀ i j : Fin b.length, i ≠ j → Disjoint (b.get i).s (b.get j).s)
    (h2' : ∀ i j : Fin b.length, i ≠ j → (b.get i).r ≠ (b.get j).r)
    (h3' : ∀ i : Fin b.length, (b.get i).r < b.length) :
    HEq (preSliceToRankTuple a h1 h2 h3) (preSliceToRankTuple b h1' h2' h3') := by
  revert h1 h2 h3 h1' h2' h3'
  subst b
  intro h1 h2 h3 h1' h2' h3'
  rfl

/-- `preSliceToRankTuple`'s `rankProfile` respects equality of the underlying
    pre-slice (the index is cast along the resulting length equality). -/
lemma preSliceToRankTuple_rankProfile_eq_of_eq {a b : PreSlice Q} (h : a = b)
    (h1 : ∀ i j : Fin a.length, i ≠ j → Disjoint (a.get i).s (a.get j).s)
    (h2 : ∀ i j : Fin a.length, i ≠ j → (a.get i).r ≠ (a.get j).r)
    (h3 : ∀ i : Fin a.length, (a.get i).r < a.length)
    (h1' : ∀ i j : Fin b.length, i ≠ j → Disjoint (b.get i).s (b.get j).s)
    (h2' : ∀ i j : Fin b.length, i ≠ j → (b.get i).r ≠ (b.get j).r)
    (h3' : ∀ i : Fin b.length, (b.get i).r < b.length)
    (i : Fin a.length) :
    (preSliceToRankTuple a h1 h2 h3).rankProfile i
      = (preSliceToRankTuple b h1' h2' h3').rankProfile (Fin.cast (congrArg List.length h) i)
          := by
  revert h1 h2 h3 h1' h2' h3'
  subst b
  intro h1 h2 h3 h1' h2' h3'
  simp

/-- **`finalComp` local `RankTuple` profile = normalized merged-slice profile.** -/
lemma finalComp_toRankTupleLocal_profile_bridge (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (h1 : ∀ a b : Fin (normalize (finalComp nba s x dec σs i).toPreSlice).length, a ≠ b →
      Disjoint ((normalize (finalComp nba s x dec σs i).toPreSlice).get a).s
        ((normalize (finalComp nba s x dec σs i).toPreSlice).get b).s)
    (h2 : ∀ a b : Fin (normalize (finalComp nba s x dec σs i).toPreSlice).length, a ≠ b →
      ((normalize (finalComp nba s x dec σs i).toPreSlice).get a).r
        ≠ ((normalize (finalComp nba s x dec σs i).toPreSlice).get b).r)
    (h3 : ∀ a : Fin (normalize (finalComp nba s x dec σs i).toPreSlice).length,
      ((normalize (finalComp nba s x dec σs i).toPreSlice).get a).r
        < (normalize (finalComp nba s x dec σs i).toPreSlice).length)
    (hdj : ∀ a b : Fin (mergedSlices nba s x dec σs i).length, a ≠ b →
      Disjoint ((mergedSlices nba s x dec σs i).get a).s
        ((mergedSlices nba s x dec σs i).get b).s)
    (l : Fin ((finalComp nba s x dec σs i).toRankTupleLocal).arity) :
    ((finalComp nba s x dec σs i).toRankTupleLocal).rankProfile l
      = (preSliceToRankTupleNormalize (mergedSlices nba s x dec σs i) hdj).rankProfile
          (Fin.cast (by
            rw [show (preSliceToRankTupleNormalize (mergedSlices nba s x dec σs i) hdj).arity
                = (normalize (mergedSlices nba s x dec σs i)).length
                from preSliceToRankTupleNormalize_arity _ _,
              MComponent.toRankTupleLocal_arity, normalize_length]
            rfl) l) := by
  have hmono : ∀ a ∈ (mergedSlices nba s x dec σs i).map (·.r),
      ∀ b ∈ (mergedSlices nba s x dec σs i).map (·.r), a < b →
      rankShift (allRanks nba s x dec σs) a < rankShift (allRanks nba s x dec σs) b := by
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
    subst hje
    exact rankShift_lt_of_lt_of_mem (mem_allRanks_get nba s x dec σs i ⟨j, hj⟩) hab
  have hnorm : normalize (finalComp nba s x dec σs i).toPreSlice
      = normalize (mergedSlices nba s x dec σs i) := by
    rw [finalComp_toPreSlice_eq_map_relabel, normalize_map_relabel _ _ hmono]
  trans ((preSliceToRankTuple (normalize (finalComp nba s x dec σs i).toPreSlice)
      h1 h2 h3).rankProfile
    (Fin.cast (by
        rw [preSliceToRankTuple_arity, normalize_length, MComponent.toPreSlice_length,
          MComponent.toRankTupleLocal_arity]) l :
      Fin (preSliceToRankTuple (normalize (finalComp nba s x dec σs i).toPreSlice)
        h1 h2 h3).arity))
  · exact toRankTupleLocal_finalComp_profile_eq_raw nba s x dec σs i h1 h2 h3 l
  · trans ((preSliceToRankTuple (normalize (mergedSlices nba s x dec σs i))
        (hnorm ▸ h1) (hnorm ▸ h2) (hnorm ▸ h3)).rankProfile
      (Fin.cast (congrArg List.length hnorm)
        (Fin.cast (by
            rw [preSliceToRankTuple_arity, normalize_length, MComponent.toPreSlice_length,
              MComponent.toRankTupleLocal_arity]) l :
          Fin (preSliceToRankTuple (normalize (finalComp nba s x dec σs i).toPreSlice)
            h1 h2 h3).arity) :
        Fin (preSliceToRankTuple (normalize (mergedSlices nba s x dec σs i))
          (hnorm ▸ h1) (hnorm ▸ h2) (hnorm ▸ h3)).arity))
    · exact preSliceToRankTuple_rankProfile_eq_of_eq hnorm h1 h2 h3
        (hnorm ▸ h1) (hnorm ▸ h2) (hnorm ▸ h3) _
    · congr 1

/-- **`mergedSlices` as a merge of the decomposed (relabeled base ++ Snew) slice.** -/
lemma mergedSlices_eq_mergeSlice_general (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hz : 0 < (mPruneOf nba s x dec i).slice.length) :
    mergedSlices nba s x dec σs i
      = mergeSlice
          (((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
              (dec := dec)).slice).map
            (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))
            ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
                  (mStep nba s x).poolSize + i⟩])
          ((mPruneOf_slice_general_relabel nba s x dec i hpos hne hsub hneed) ▸
            σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
              (mGreen nba s x dec) hz) := by
  rw [mergedSlices_pos nba s x dec σs i hz]
  exact mergeSlice_transport (mPruneOf_slice_general_relabel nba s x dec i hpos hne hsub
      hneed) _

/-- **Merge is relabel-invariant under normalization.** -/
lemma normalize_mergeSlice_map_relabel {base : PreSlice Q} {k K : ℕ} {φ : ℕ → ℕ}
    (σg : MergeSpec (base.map (PreEntry.relabel φ)) K)
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K) :
    normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)
      = normalize (mergeSlice base (σg.unrelabel hmono hκ)) := by
  have hmono' : ∀ a ∈ (mergeSlice base (σg.unrelabel hmono hκ)).map (·.r),
      ∀ b ∈ (mergeSlice base (σg.unrelabel hmono hκ)).map (·.r), a < b → φ a < φ b := by
    intro a ha b hb hab
    exact hmono a (List.mem_cons_of_mem _ (mergeSlice_ranks_subset _ a ha))
      b (List.mem_cons_of_mem _ (mergeSlice_ranks_subset _ b hb)) hab
  rw [mergeSlice_unrelabel_map_relabel σg hmono hκ]
  exact normalize_map_relabel (mergeSlice base (σg.unrelabel hmono hκ)) φ hmono'

/-- **Merge is relabel-invariant (profile level).** -/
lemma mergeSlice_map_relabel_profile_eq {base : PreSlice Q} {k K : ℕ} {φ : ℕ → ℕ}
    (σg : MergeSpec (base.map (PreEntry.relabel φ)) K)
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K)
    (h1 : ∀ i j : Fin (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).length,
      i ≠ j → Disjoint ((normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).get i).s
        ((normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).get j).s)
    (h2 : ∀ i j : Fin (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).length,
      i ≠ j → ((normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).get i).r
        ≠ ((normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).get j).r)
    (h3 : ∀ i : Fin (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).length,
      ((normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).get i).r
        < (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).length)
    (h1' : ∀ i j : Fin (normalize (mergeSlice base (σg.unrelabel hmono hκ))).length,
      i ≠ j → Disjoint ((normalize (mergeSlice base (σg.unrelabel hmono hκ))).get i).s
        ((normalize (mergeSlice base (σg.unrelabel hmono hκ))).get j).s)
    (h2' : ∀ i j : Fin (normalize (mergeSlice base (σg.unrelabel hmono hκ))).length,
      i ≠ j → ((normalize (mergeSlice base (σg.unrelabel hmono hκ))).get i).r
        ≠ ((normalize (mergeSlice base (σg.unrelabel hmono hκ))).get j).r)
    (h3' : ∀ i : Fin (normalize (mergeSlice base (σg.unrelabel hmono hκ))).length,
      ((normalize (mergeSlice base (σg.unrelabel hmono hκ))).get i).r
        < (normalize (mergeSlice base (σg.unrelabel hmono hκ))).length)
    (i : Fin (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).length) :
    (preSliceToRankTuple (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg))
        h1 h2 h3).rankProfile i
      = (preSliceToRankTuple (normalize (mergeSlice base (σg.unrelabel hmono hκ)))
          h1' h2' h3').rankProfile (Fin.cast (congrArg List.length
            (normalize_mergeSlice_map_relabel σg hmono hκ)) i) :=
  preSliceToRankTuple_rankProfile_eq_of_eq
    (normalize_mergeSlice_map_relabel σg hmono hκ) h1 h2 h3 h1' h2' h3' i

/-- **Merge is relabel-invariant (normalized-wrapper profile level).**  The
    `preSliceToRankTupleNormalize` form of `mergeSlice_map_relabel_profile_eq`;
    the normalized side conditions come from the extractors, so only the raw
    disjointness hypotheses are needed. -/
lemma profile_map_relabel_normalize {base : PreSlice Q} {k K : ℕ} {φ : ℕ → ℕ}
    (σg : MergeSpec (base.map (PreEntry.relabel φ)) K)
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K)
    (hdj_rel : ∀ i j : Fin (mergeSlice (base.map (PreEntry.relabel φ)) σg).length, i ≠ j →
      Disjoint ((mergeSlice (base.map (PreEntry.relabel φ)) σg).get i).s
        ((mergeSlice (base.map (PreEntry.relabel φ)) σg).get j).s)
    (hdj_base : ∀ i j : Fin (mergeSlice base (σg.unrelabel hmono hκ)).length, i ≠ j →
      Disjoint ((mergeSlice base (σg.unrelabel hmono hκ)).get i).s
        ((mergeSlice base (σg.unrelabel hmono hκ)).get j).s)
    (i : Fin (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).length) :
    (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)
        hdj_rel).rankProfile i
      = (preSliceToRankTupleNormalize (mergeSlice base (σg.unrelabel hmono hκ))
          hdj_base).rankProfile
          (Fin.cast (congrArg List.length (normalize_mergeSlice_map_relabel σg hmono hκ)) i)
              := by
  change (preSliceToRankTuple (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg))
      (normalize_pairwise_disjoint_of _ hdj_rel) (normalize_rank_ne_of _)
      (normalize_rank_lt_of _)).rankProfile i
    = (preSliceToRankTuple (normalize (mergeSlice base (σg.unrelabel hmono hκ)))
      (normalize_pairwise_disjoint_of _ hdj_base) (normalize_rank_ne_of _)
      (normalize_rank_lt_of _)).rankProfile
      (Fin.cast (congrArg List.length (normalize_mergeSlice_map_relabel σg hmono hκ)) i)
  exact mergeSlice_map_relabel_profile_eq σg hmono hκ _ _ _ _ _ _ i

/-- **Generic case-B composition.**  If `m` decomposes as the relabeled base
    merge plus a fresh above-all entry `e` (`hdecomp`), then `m`'s profile at an
    old index equals the *unrelabeled* base merge's profile: the fresh entry is
    appended without disturbing old positions (`profile_append_right_of_eq`), and
    the relabel is profile-invariant (`profile_map_relabel_normalize`). -/
lemma profile_of_decomp_map_relabel {m base : PreSlice Q} {e : PreEntry Q} {k K : ℕ}
    {φ : ℕ → ℕ} {σr' : MergeSpec (base.map (PreEntry.relabel φ)) K}
    (hdecomp : m = mergeSlice (base.map (PreEntry.relabel φ)) σr' ++ [e])
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K)
    (hdj_m : ∀ a b : Fin m.length, a ≠ b → Disjoint (m.get a).s (m.get b).s)
    (hdj_rel : ∀ a b : Fin (mergeSlice (base.map (PreEntry.relabel φ)) σr').length, a ≠ b →
      Disjoint ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get a).s
        ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get b).s)
    (hinj_rel : ∀ a b : Fin (mergeSlice (base.map (PreEntry.relabel φ)) σr').length, a ≠ b →
      ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get a).r
        ≠ ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get b).r)
    (hdisj : ∀ a : Fin (mergeSlice (base.map (PreEntry.relabel φ)) σr').length,
      Disjoint e.s ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get a).s)
    (hbig : ∀ e' ∈ mergeSlice (base.map (PreEntry.relabel φ)) σr', e'.r < e.r)
    (hdj_base : ∀ a b : Fin (mergeSlice base (σr'.unrelabel hmono hκ)).length, a ≠ b →
      Disjoint ((mergeSlice base (σr'.unrelabel hmono hκ)).get a).s
        ((mergeSlice base (σr'.unrelabel hmono hκ)).get b).s)
    (j : Fin (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σr')).length)
    (idx : Fin (preSliceToRankTupleNormalize m hdj_m).arity)
    (hidx : (idx : ℕ) = (j : ℕ)) :
    (preSliceToRankTupleNormalize m hdj_m).rankProfile idx
      = (preSliceToRankTupleNormalize (mergeSlice base (σr'.unrelabel hmono hκ))
          hdj_base).rankProfile (Fin.cast (congrArg List.length
            (normalize_mergeSlice_map_relabel σr' hmono hκ)) j) := by
  trans (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σr')
    hdj_rel).rankProfile j
  · exact profile_append_right_of_eq hdecomp hdj_m hdj_rel hinj_rel hdisj hbig j idx hidx
  · exact profile_map_relabel_normalize σr' hmono hκ hdj_rel hdj_base j

/-- **Generic case-A composition.**  If `m` is the relabeled base merge with the
    fresh entry `e` *joining the top prefix group* (`hdecomp`, `hjoin`), then
    `m`'s profile at an index equals the *unrelabeled* base merge's profile: the
    join leaves the merged rank list unchanged (`mergeSlice_profile_of_join`),
    and the relabel is profile-invariant (`profile_map_relabel_normalize`). -/
lemma profile_of_join_map_relabel {m base : PreSlice Q} {e : PreEntry Q} {k K : ℕ}
    {φ : ℕ → ℕ} {σg : MergeSpec ((base.map (PreEntry.relabel φ)) ++ [e]) K}
    (hdecomp : m = mergeSlice ((base.map (PreEntry.relabel φ)) ++ [e]) σg)
    (hne : 0 < (base.map (PreEntry.relabel φ)).length)
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K)
    (hdj_m : ∀ a b : Fin m.length, a ≠ b → Disjoint (m.get a).s (m.get b).s)
    (hdj_rel : ∀ a b : Fin (mergeSlice (base.map (PreEntry.relabel φ))
        (σg.restrictPrefix hne)).length, a ≠ b →
      Disjoint ((mergeSlice (base.map (PreEntry.relabel φ)) (σg.restrictPrefix hne)).get a).s
        ((mergeSlice (base.map (PreEntry.relabel φ)) (σg.restrictPrefix hne)).get b).s)
    (hinj : ∀ (a b : ℕ) (ha : a < ((base.map (PreEntry.relabel φ)) ++ [e]).length)
      (hb : b < ((base.map (PreEntry.relabel φ)) ++ [e]).length), a ≠ b →
      (((base.map (PreEntry.relabel φ)) ++ [e])[a]'ha).r
        ≠ (((base.map (PreEntry.relabel φ)) ++ [e])[b]'hb).r)
    (hjoin : (σg.grp (⟨(base.map (PreEntry.relabel φ)).length, by simp⟩ :
        Fin (((base.map (PreEntry.relabel φ)) ++ [e]).length)) : ℕ)
      = (σg.restrictPrefix hne).grpMax)
    (hbig : ∀ e' ∈ base.map (PreEntry.relabel φ), e'.r < e.r)
    (hlen : (mergeSlice ((base.map (PreEntry.relabel φ)) ++ [e]) σg).length
      = (mergeSlice (base.map (PreEntry.relabel φ)) (σg.restrictPrefix hne)).length)
    (hdj_base : ∀ a b : Fin (mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono
        hκ)).length,
      a ≠ b → Disjoint ((mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono hκ)).get a).s
        ((mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono hκ)).get b).s)
    (j : Fin (normalize
      (mergeSlice (base.map (PreEntry.relabel φ)) (σg.restrictPrefix hne))).length)
    (idx : Fin (preSliceToRankTupleNormalize m hdj_m).arity)
    (hidx : (idx : ℕ) = (j : ℕ)) :
    (preSliceToRankTupleNormalize m hdj_m).rankProfile idx
      = (preSliceToRankTupleNormalize
          (mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono hκ)) hdj_base).rankProfile
          (Fin.cast (congrArg List.length
            (normalize_mergeSlice_map_relabel (σg.restrictPrefix hne) hmono hκ)) j) := by
  subst hdecomp
  trans (preSliceToRankTupleNormalize
    (mergeSlice (base.map (PreEntry.relabel φ)) (σg.restrictPrefix hne)) hdj_rel).rankProfile j
  · have hA := mergeSlice_profile_of_join σg hne hdj_m hdj_rel hinj hjoin hbig hlen idx
    rw [hA]
    congr 1
    exact Fin.ext hidx
  · exact profile_map_relabel_normalize (σg.restrictPrefix hne) hmono hκ hdj_rel hdj_base j

/-- **State-level merge relabel invariance.**  State-level form of
    `profile_map_relabel_normalize`: merging the relabeled base slice gives `q`
    the same rank-profile as merging the unrelabeled base slice. -/
lemma rankProfileOf_map_relabel {base : PreSlice Q} {k K : ℕ} {φ : ℕ → ℕ}
    (σg : MergeSpec (base.map (PreEntry.relabel φ)) K)
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K)
    (hdj_rel : ∀ a b : Fin (mergeSlice (base.map (PreEntry.relabel φ)) σg).length, a ≠ b →
      Disjoint ((mergeSlice (base.map (PreEntry.relabel φ)) σg).get a).s
        ((mergeSlice (base.map (PreEntry.relabel φ)) σg).get b).s)
    (hdj_base : ∀ a b : Fin (mergeSlice base (σg.unrelabel hmono hκ)).length, a ≠ b →
      Disjoint ((mergeSlice base (σg.unrelabel hmono hκ)).get a).s
        ((mergeSlice base (σg.unrelabel hmono hκ)).get b).s)
    (q : Q) (j : Fin (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)).length)
    (hqj : q ∈ (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)
      hdj_rel).sets j)
    (hq_rel : q ∈ (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)
      hdj_rel).Qt)
    (hq_base : q ∈ (preSliceToRankTupleNormalize (mergeSlice base (σg.unrelabel hmono hκ))
      hdj_base).Qt) :
    (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)
        hdj_rel).rankProfileOf q hq_rel
      = (preSliceToRankTupleNormalize (mergeSlice base (σg.unrelabel hmono hκ))
          hdj_base).rankProfileOf q hq_base := by
  have hN : normalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)
      = normalize (mergeSlice base (σg.unrelabel hmono hκ)) :=
    normalize_mergeSlice_map_relabel σg hmono hκ
  rw [RankTuple.rankProfileOf_eq_of_mem
    (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σg) hdj_rel)
    q hq_rel j hqj]
  have hqj' : q ∈ (preSliceToRankTupleNormalize (mergeSlice base (σg.unrelabel hmono hκ))
      hdj_base).sets (Fin.cast (congrArg List.length hN) j) := by
    rw [preSliceToRankTupleNormalize_sets] at hqj
    change q ∈ ((normalize (mergeSlice base (σg.unrelabel hmono hκ))).get
      (Fin.cast (congrArg List.length hN) j)).s
    rw [List.get_eq_getElem, getElem_congr_coll hN.symm]
    exact hqj
  rw [RankTuple.rankProfileOf_eq_of_mem
    (preSliceToRankTupleNormalize (mergeSlice base (σg.unrelabel hmono hκ)) hdj_base)
    q hq_base _ hqj']
  exact profile_map_relabel_normalize σg hmono hκ hdj_rel hdj_base j

/-- **Merge relabel preserves `Qt`:** merging the relabeled base slice and the
    unrelabeled base slice have the same total state set (relabeling preserves
    sets, and the normalized merged slices are equal). -/
lemma Qt_map_relabel_merge {base : PreSlice Q} {k K : ℕ} {φ : ℕ → ℕ}
    (σg : MergeSpec (base.map (PreEntry.relabel φ)) K)
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K)
    (hdj_rel : ∀ a b : Fin (mergeSlice (base.map (PreEntry.relabel φ)) σg).length, a ≠ b →
      Disjoint ((mergeSlice (base.map (PreEntry.relabel φ)) σg).get a).s
        ((mergeSlice (base.map (PreEntry.relabel φ)) σg).get b).s)
    (hdj_base : ∀ a b : Fin (mergeSlice base (σg.unrelabel hmono hκ)).length, a ≠ b →
      Disjoint ((mergeSlice base (σg.unrelabel hmono hκ)).get a).s
        ((mergeSlice base (σg.unrelabel hmono hκ)).get b).s) :
    (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σg)
        hdj_rel).Qt
      = (preSliceToRankTupleNormalize (mergeSlice base (σg.unrelabel hmono hκ))
          hdj_base).Qt := by
  rw [Qt_preSliceToRankTupleNormalize, Qt_preSliceToRankTupleNormalize,
    normalize_mergeSlice_map_relabel σg hmono hκ]

/-- **State-level generic case-B composition.**  If `m` decomposes as the
    relabeled base merge plus a fresh above-all entry `e` (`hdecomp`), then a
    state `q` living below `e` (at position `j` of the base merge) has the same
    rank-profile in `m` as in the *unrelabeled* base merge.  State-level form of
    `profile_of_decomp_map_relabel`. -/
lemma rankProfileOf_decomp_map_relabel {m base : PreSlice Q} {e : PreEntry Q} {k K : ℕ}
    {φ : ℕ → ℕ} {σr' : MergeSpec (base.map (PreEntry.relabel φ)) K}
    (hdecomp : m = mergeSlice (base.map (PreEntry.relabel φ)) σr' ++ [e])
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K)
    (hdj_m : ∀ a b : Fin m.length, a ≠ b → Disjoint (m.get a).s (m.get b).s)
    (hdj_rel : ∀ a b : Fin (mergeSlice (base.map (PreEntry.relabel φ)) σr').length, a ≠ b →
      Disjoint ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get a).s
        ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get b).s)
    (hinj_rel : ∀ a b : Fin (mergeSlice (base.map (PreEntry.relabel φ)) σr').length, a ≠ b →
      ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get a).r
        ≠ ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get b).r)
    (hdisj : ∀ a : Fin (mergeSlice (base.map (PreEntry.relabel φ)) σr').length,
      Disjoint e.s ((mergeSlice (base.map (PreEntry.relabel φ)) σr').get a).s)
    (hbig : ∀ e' ∈ mergeSlice (base.map (PreEntry.relabel φ)) σr', e'.r < e.r)
    (hdj_base : ∀ a b : Fin (mergeSlice base (σr'.unrelabel hmono hκ)).length, a ≠ b →
      Disjoint ((mergeSlice base (σr'.unrelabel hmono hκ)).get a).s
        ((mergeSlice base (σr'.unrelabel hmono hκ)).get b).s)
    (q : Q) (j : Fin (normalize (mergeSlice (base.map (PreEntry.relabel φ)) σr')).length)
    (hqj : q ∈ (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σr')
      hdj_rel).sets j)
    (hq_m : q ∈ (preSliceToRankTupleNormalize m hdj_m).Qt)
    (hq_rel : q ∈ (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σr')
      hdj_rel).Qt)
    (hq_base : q ∈ (preSliceToRankTupleNormalize (mergeSlice base (σr'.unrelabel hmono hκ))
      hdj_base).Qt) :
    (preSliceToRankTupleNormalize m hdj_m).rankProfileOf q hq_m
      = (preSliceToRankTupleNormalize (mergeSlice base (σr'.unrelabel hmono hκ))
          hdj_base).rankProfileOf q hq_base := by
  subst hdecomp
  trans (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ)) σr')
    hdj_rel).rankProfileOf q hq_rel
  · exact rankProfileOf_append_right hdj_rel hinj_rel hdisj hbig q j hqj hq_rel hq_m
  · exact rankProfileOf_map_relabel σr' hmono hκ hdj_rel hdj_base q j hqj hq_rel hq_base

/-- **State-level generic case-A composition.**  If `m` is the relabeled base
    merge with the fresh entry `e` *joining the top prefix group* (`hdecomp`,
    `hjoin`), then a run state `q` (not in `e`) has the same rank-profile in `m`
    as in the *unrelabeled* base merge: the join leaves `q`'s group unchanged
    (`rankProfileOf_join`), and the relabel is profile-invariant
    (`rankProfileOf_map_relabel`). -/
lemma rankProfileOf_join_map_relabel {m base : PreSlice Q} {e : PreEntry Q} {k K : ℕ}
    {φ : ℕ → ℕ} {σg : MergeSpec ((base.map (PreEntry.relabel φ)) ++ [e]) K}
    (hdecomp : m = mergeSlice ((base.map (PreEntry.relabel φ)) ++ [e]) σg)
    (hne : 0 < (base.map (PreEntry.relabel φ)).length)
    (hmono : ∀ a ∈ k :: base.map (·.r), ∀ b ∈ k :: base.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K)
    (hdj_m : ∀ a b : Fin m.length, a ≠ b → Disjoint (m.get a).s (m.get b).s)
    (hdj_rel : ∀ a b : Fin (mergeSlice (base.map (PreEntry.relabel φ))
        (σg.restrictPrefix hne)).length, a ≠ b →
      Disjoint ((mergeSlice (base.map (PreEntry.relabel φ)) (σg.restrictPrefix hne)).get a).s
        ((mergeSlice (base.map (PreEntry.relabel φ)) (σg.restrictPrefix hne)).get b).s)
    (hinj : ∀ (a b : ℕ) (ha : a < ((base.map (PreEntry.relabel φ)) ++ [e]).length)
      (hb : b < ((base.map (PreEntry.relabel φ)) ++ [e]).length), a ≠ b →
      (((base.map (PreEntry.relabel φ)) ++ [e])[a]'ha).r
        ≠ (((base.map (PreEntry.relabel φ)) ++ [e])[b]'hb).r)
    (hjoin : (σg.grp (⟨(base.map (PreEntry.relabel φ)).length, by simp⟩ :
        Fin (((base.map (PreEntry.relabel φ)) ++ [e]).length)) : ℕ)
      = (σg.restrictPrefix hne).grpMax)
    (hbig : ∀ e' ∈ base.map (PreEntry.relabel φ), e'.r < e.r)
    (hlen : (mergeSlice ((base.map (PreEntry.relabel φ)) ++ [e]) σg).length
      = (mergeSlice (base.map (PreEntry.relabel φ)) (σg.restrictPrefix hne)).length)
    (hdj_base : ∀ a b : Fin (mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono
        hκ)).length,
      a ≠ b → Disjoint ((mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono hκ)).get a).s
        ((mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono hκ)).get b).s)
    (q : Q) (hqne : q ∉ e.s)
    (j : Fin (normalize m).length)
    (hqj : q ∈ (preSliceToRankTupleNormalize m hdj_m).sets j)
    (hq_m : q ∈ (preSliceToRankTupleNormalize m hdj_m).Qt)
    (hq_rel : q ∈ (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ))
        (σg.restrictPrefix hne)) hdj_rel).Qt)
    (hq_base : q ∈ (preSliceToRankTupleNormalize
      (mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono hκ)) hdj_base).Qt) :
    (preSliceToRankTupleNormalize m hdj_m).rankProfileOf q hq_m
      = (preSliceToRankTupleNormalize
          (mergeSlice base ((σg.restrictPrefix hne).unrelabel hmono hκ)) hdj_base).rankProfileOf
          q hq_base := by
  subst hdecomp
  trans (preSliceToRankTupleNormalize (mergeSlice (base.map (PreEntry.relabel φ))
    (σg.restrictPrefix hne)) hdj_rel).rankProfileOf q hq_rel
  · exact rankProfileOf_join σg hne hdj_m hdj_rel hinj hjoin hbig hlen q hqne j hqj hq_m hq_rel
  · obtain ⟨j_rel, hqj_rel⟩ := exists_sets_of_mem_Qt _ hdj_rel q hq_rel
    exact rankProfileOf_map_relabel (σg.restrictPrefix hne) hmono hκ hdj_rel hdj_base q
      j_rel hqj_rel hq_rel hq_base

/-- `preSliceToRankTuple` is independent of its side-condition proofs. -/
lemma preSliceToRankTuple_proof_irrel {ps : PreSlice Q}
    (h1 : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h2 : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h3 : ∀ i : Fin ps.length, (ps.get i).r < ps.length)
    (h1' : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h2' : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h3' : ∀ i : Fin ps.length, (ps.get i).r < ps.length) :
    preSliceToRankTuple ps h1 h2 h3 = preSliceToRankTuple ps h1' h2' h3' := by
  apply RankTuple.ext rfl
  · apply heq_of_eq
    rfl
  · apply heq_of_eq
    funext i
    exact Fin.ext rfl

/-- The wrapper `preSliceToRankTupleNormalize` equals the raw builder at any
    explicit normalized side conditions (proof-irrelevant). -/
lemma preSliceToRankTupleNormalize_eq_raw (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h1 : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s)
    (h2 : ∀ i j : Fin (normalize ps).length, i ≠ j →
      ((normalize ps).get i).r ≠ ((normalize ps).get j).r)
    (h3 : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).r < (normalize ps).length) :
    preSliceToRankTupleNormalize ps hdj = preSliceToRankTuple (normalize ps) h1 h2 h3 :=
  preSliceToRankTuple_proof_irrel _ _ _ _ _ _

/-- `preSliceToRankTupleNormalize`'s `rankProfile` respects equality of the
    underlying pre-slice (with explicit normalized side conditions). -/
lemma preSliceToRankTupleNormalize_rankProfile_congr {a b : PreSlice Q} (h : a = b)
    (hdja : ∀ i j : Fin a.length, i ≠ j → Disjoint (a.get i).s (a.get j).s)
    (hdjb : ∀ i j : Fin b.length, i ≠ j → Disjoint (b.get i).s (b.get j).s)
    (h1 : ∀ i j : Fin (normalize a).length, i ≠ j →
      Disjoint ((normalize a).get i).s ((normalize a).get j).s)
    (h2 : ∀ i j : Fin (normalize a).length, i ≠ j →
      ((normalize a).get i).r ≠ ((normalize a).get j).r)
    (h3 : ∀ i : Fin (normalize a).length, ((normalize a).get i).r < (normalize a).length)
    (h1' : ∀ i j : Fin (normalize b).length, i ≠ j →
      Disjoint ((normalize b).get i).s ((normalize b).get j).s)
    (h2' : ∀ i j : Fin (normalize b).length, i ≠ j →
      ((normalize b).get i).r ≠ ((normalize b).get j).r)
    (h3' : ∀ i : Fin (normalize b).length, ((normalize b).get i).r < (normalize b).length)
    (l : Fin (normalize a).length) :
    (preSliceToRankTupleNormalize a hdja).rankProfile l
      = (preSliceToRankTupleNormalize b hdjb).rankProfile
          (Fin.cast (by
            show (normalize a).length = (preSliceToRankTupleNormalize b hdjb).arity
            rw [show (preSliceToRankTupleNormalize b hdjb).arity
              = (normalize b).length from preSliceToRankTupleNormalize_arity _ _]
            rw [normalize_length, normalize_length, h]) l) := by
  have hnorm : normalize a = normalize b := congrArg normalize h
  change (preSliceToRankTuple (normalize a) h1 h2 h3).rankProfile l
      = (preSliceToRankTuple (normalize b) h1' h2' h3').rankProfile
          (Fin.cast (congrArg List.length hnorm) l)
  exact preSliceToRankTuple_rankProfile_eq_of_eq hnorm h1 h2 h3 h1' h2' h3' l


end LeanNbadet.Determinize
