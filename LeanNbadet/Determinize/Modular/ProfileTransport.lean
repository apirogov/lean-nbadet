/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transport

/-!
# Modular profile transport

The hcomp/profile correspondence used by the modular successor analysis.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

open LeanNbadet.Determinize.Soundness MacroState

attribute [local instance] Classical.propDecidable

/-- **Case-B merged profile invariance (append direction).** -/
lemma mergeSlice_append_profile_B {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σg : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (hdj_bpe : ∀ a b : Fin (mergeSlice ps (σg.restrictPrefix hne) ++ [e]).length, a ≠ b →
      Disjoint ((mergeSlice ps (σg.restrictPrefix hne) ++ [e]).get a).s
        ((mergeSlice ps (σg.restrictPrefix hne) ++ [e]).get b).s)
    (hdj_ext : ∀ a b : Fin (mergeSlice (ps ++ [e]) σg).length, a ≠ b →
      Disjoint ((mergeSlice (ps ++ [e]) σg).get a).s ((mergeSlice (ps ++ [e]) σg).get b).s)
    (hdj_base : ∀ a b : Fin (mergeSlice ps (σg.restrictPrefix hne)).length, a ≠ b →
      Disjoint ((mergeSlice ps (σg.restrictPrefix hne)).get a).s
        ((mergeSlice ps (σg.restrictPrefix hne)).get b).s)
    (hinj_base : ∀ a b : Fin (mergeSlice ps (σg.restrictPrefix hne)).length, a ≠ b →
      ((mergeSlice ps (σg.restrictPrefix hne)).get a).r
        ≠ ((mergeSlice ps (σg.restrictPrefix hne)).get b).r)
    (hdisj_base : ∀ a : Fin (mergeSlice ps (σg.restrictPrefix hne)).length,
      Disjoint e.s ((mergeSlice ps (σg.restrictPrefix hne)).get a).s)
    (h1' : ∀ i j : Fin (normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).length, i ≠
        j →
      Disjoint ((normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).get i).s
        ((normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).get j).s)
    (h2' : ∀ i j : Fin (normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).length, i ≠
        j →
      ((normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).get i).r
        ≠ ((normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).get j).r)
    (h3' : ∀ i : Fin (normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).length,
      ((normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).get i).r
        < (normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).length)
    (h1 : ∀ i j : Fin (normalize (mergeSlice (ps ++ [e]) σg)).length, i ≠ j →
      Disjoint ((normalize (mergeSlice (ps ++ [e]) σg)).get i).s
        ((normalize (mergeSlice (ps ++ [e]) σg)).get j).s)
    (h2 : ∀ i j : Fin (normalize (mergeSlice (ps ++ [e]) σg)).length, i ≠ j →
      ((normalize (mergeSlice (ps ++ [e]) σg)).get i).r
        ≠ ((normalize (mergeSlice (ps ++ [e]) σg)).get j).r)
    (h3 : ∀ i : Fin (normalize (mergeSlice (ps ++ [e]) σg)).length,
      ((normalize (mergeSlice (ps ++ [e]) σg)).get i).r
        < (normalize (mergeSlice (ps ++ [e]) σg)).length)
    (hsep : (σg.restrictPrefix hne).grpMax + 1
      = (σg.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ))
    (hnodup : ((mergeSlice ps (σg.restrictPrefix hne)).map (·.r)).Nodup)
    (hbig : ∀ e' ∈ mergeSlice ps (σg.restrictPrefix hne), e'.r < e.r)
    (i : Fin (normalize (mergeSlice ps (σg.restrictPrefix hne))).length) :
    (preSliceToRankTupleNormalize (mergeSlice ps (σg.restrictPrefix hne))
        hdj_base).rankProfile i
      = (preSliceToRankTupleNormalize (mergeSlice (ps ++ [e]) σg) hdj_ext).rankProfile
          (Fin.cast (by
            have happ : (normalize (mergeSlice ps (σg.restrictPrefix hne))).length + 1
                = (normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).length :=
              (normalize_append_length_of_lt
                (mergeSlice ps (σg.restrictPrefix hne)) e hnodup hbig).symm
            have hext : (normalize (mergeSlice ps (σg.restrictPrefix hne) ++ [e])).length
                = (normalize (mergeSlice (ps ++ [e]) σg)).length :=
              congrArg List.length (congrArg normalize
                (mergeSlice_restrict_last σg hne hsep).symm)
            exact (happ.trans hext).trans (preSliceToRankTupleNormalize_arity _ _).symm)
            (Fin.castSucc i)) := by
  have hb := preSliceToRankTupleNormalize_profile_append hdj_base hinj_base hdisj_base hbig i
  rw [hb]
  exact preSliceToRankTupleNormalize_rankProfile_congr
    (mergeSlice_restrict_last σg hne hsep).symm hdj_bpe hdj_ext h1' h2' h3' h1 h2 h3 _

/-- `profileLEk` is reflexive. -/
lemma profileLEk_refl (k : ℕ) (a : List ℕ) : profileLEk k a a := Or.inr rfl

/-- Equal profiles satisfy `profileLEk` at every cut. -/
lemma profileLEk_of_eq {a b : List ℕ} {k : ℕ} (h : a = b) : profileLEk k a b := by
  subst h
  exact profileLEk_refl k a

/-- `hcomp`'s `RankTuple` equals the raw normalized merge-slice builder. -/
lemma hcomp_toRankTuple_eq {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (LeanNbadet.Determinize.step nba c x)).slice t)
    (hdj : ∀ i j : Fin (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
        σ).length,
      i ≠ j → Disjoint ((mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ).get
          i).s
        ((mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ).get j).s) :
    (hcomp nba c x σ).toRankTuple
      = preSliceToRankTupleNormalize
          (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ) hdj := by
  apply RankTuple.ext rfl
  · apply heq_of_eq
    rfl
  · apply heq_of_eq
    funext i
    exact Fin.ext rfl

/-- `hcomp`'s total state set is the normalized merged slice's (both are the
    union of the `mergeNormSlice` sets). -/
lemma hcomp_Qt_eq_preSlice {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (LeanNbadet.Determinize.step nba c x)).slice t)
    (hdj : ∀ i j : Fin (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
        σ).length,
      i ≠ j → Disjoint ((mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ).get
          i).s
        ((mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ).get j).s) :
    (hcomp nba c x σ).Qt
      = (preSliceToRankTupleNormalize
          (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ) hdj).Qt := by
  rw [Qt_preSliceToRankTupleNormalize, RankTuple.Qt]
  rfl

/-- State-level `rankProfileOf` bridge for `hcomp`. -/
lemma hcomp_rankProfileOf_eq {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (LeanNbadet.Determinize.step nba c x)).slice t)
    (hdj : ∀ i j : Fin (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
        σ).length,
      i ≠ j → Disjoint ((mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ).get
          i).s
        ((mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ).get j).s)
    (q : Q) (hq1 : q ∈ (hcomp nba c x σ).Qt)
    (hq2 : q ∈ (preSliceToRankTupleNormalize
      (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ) hdj).Qt) :
    (hcomp nba c x σ).rankProfileOf q hq1
      = (preSliceToRankTupleNormalize
          (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ)
          hdj).rankProfileOf q hq2 := by
  have har : (hcomp nba c x σ).toRankTuple.arity
      = (preSliceToRankTupleNormalize
          (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ)
          hdj).arity := by
    rw [hcomp_arity_eq, preSliceToRankTupleNormalize_arity]
    rfl
  refine RankTuple.rankProfileOf_cast_eq (hcomp nba c x σ).toRankTuple _
    har ?_ ?_ q hq1 hq2
  · intro i
    change ((normalize (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ)).get
        i).s
      = ((normalize (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ)).get
          (Fin.cast har i)).s
    congr 1
  · intro i
    change ((normalize (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ)).get
        i).r
      = ((normalize (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ)).get
          (Fin.cast har i)).r
    congr 1

/-- `finalComp`'s local-view sets are the merged slice's sets (at the matching
    index). -/
lemma finalComp_toRankTupleLocal_sets_apply (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (a : Fin ((finalComp nba s x dec σs i).toRankTupleLocal).arity) :
    ((finalComp nba s x dec σs i).toRankTupleLocal).sets a
      = ((mergedSlices nba s x dec σs i).get ⟨a.val, by
          exact lt_of_lt_of_eq a.2 (show
            ((finalComp nba s x dec σs i).toRankTupleLocal).arity
              = (mergedSlices nba s x dec σs i).length from rfl)⟩).s := rfl

/-- State-level `rankProfileOf` bridge for `finalComp` (raw form). -/
lemma finalComp_rankProfileOf_bridge_raw (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hnorm : normalize (finalComp nba s x dec σs i).toPreSlice
      = normalize (mergedSlices nba s x dec σs i))
    (h1 : ∀ a b : Fin (normalize (mergedSlices nba s x dec σs i)).length, a ≠ b →
      Disjoint ((normalize (mergedSlices nba s x dec σs i)).get a).s
        ((normalize (mergedSlices nba s x dec σs i)).get b).s)
    (h2 : ∀ a b : Fin (normalize (mergedSlices nba s x dec σs i)).length, a ≠ b →
      ((normalize (mergedSlices nba s x dec σs i)).get a).r
        ≠ ((normalize (mergedSlices nba s x dec σs i)).get b).r)
    (h3 : ∀ a : Fin (normalize (mergedSlices nba s x dec σs i)).length,
      ((normalize (mergedSlices nba s x dec σs i)).get a).r
        < (normalize (mergedSlices nba s x dec σs i)).length)
    (q : Q) (hq1 : q ∈ ((finalComp nba s x dec σs i).toRankTupleLocal).Qt)
    (hq2 : q ∈ (preSliceToRankTuple (normalize (mergedSlices nba s x dec σs i)) h1 h2 h3).Qt) :
    ((finalComp nba s x dec σs i).toRankTupleLocal).rankProfileOf q hq1
      = (preSliceToRankTuple (normalize (mergedSlices nba s x dec σs i)) h1 h2 h3).rankProfileOf
          q hq2 := by
  have har : ((finalComp nba s x dec σs i).toRankTupleLocal).arity
      = (normalize (mergedSlices nba s x dec σs i)).length := by
    rw [MComponent.toRankTupleLocal_arity, normalize_length]
    rfl
  refine RankTuple.rankProfileOf_cast_eq ((finalComp nba s x dec σs i).toRankTupleLocal)
    (preSliceToRankTuple (normalize (mergedSlices nba s x dec σs i)) h1 h2 h3) har ?_ ?_ q hq1
        hq2
  · intro a
    rw [finalComp_toRankTupleLocal_sets_apply]
    rw [show (preSliceToRankTuple
        (normalize (mergedSlices nba s x dec σs i)) h1 h2 h3).sets
          (Fin.cast har a)
        = ((normalize (mergedSlices nba s x dec σs i)).get
          (Fin.cast har a)).s from rfl]
    rw [List.get_eq_getElem, List.get_eq_getElem,
      normalize_get_s (mergedSlices nba s x dec σs i) (Fin.cast har a).1
        (lt_of_lt_of_eq (Fin.cast har a).2
          (normalize_length (mergedSlices nba s x dec σs i)))]
    congr 1
  · intro a
    rw [toRankTupleLocal_rank_val_eq_normalize']
    rw [show ((preSliceToRankTuple (normalize (mergedSlices nba s x dec σs i)) h1 h2 h3).rank
          (Fin.cast har a)).val
        = ((normalize (mergedSlices nba s x dec σs i)).get (Fin.cast har a)).r from rfl]
    rw [getElem_congr_coll (c := normalize (finalComp nba s x dec σs i).toPreSlice)
        (d := normalize (mergedSlices nba s x dec σs i)) hnorm]
    congr 1

/-- `finalComp`'s local-view total state set is the normalized `mergedSlices`'s
    (both are the union of the `mergedSlices` sets). -/
lemma finalComp_Qt_eq_preSlice (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hdj : ∀ a b : Fin (mergedSlices nba s x dec σs i).length, a ≠ b →
      Disjoint ((mergedSlices nba s x dec σs i).get a).s
        ((mergedSlices nba s x dec σs i).get b).s) :
    ((finalComp nba s x dec σs i).toRankTupleLocal).Qt
      = (preSliceToRankTupleNormalize (mergedSlices nba s x dec σs i) hdj).Qt := by
  have har : ((finalComp nba s x dec σs i).toRankTupleLocal).arity
      = (normalize (mergedSlices nba s x dec σs i)).length := by
    rw [MComponent.toRankTupleLocal_arity, normalize_length]
    rfl
  rw [Qt_preSliceToRankTupleNormalize, RankTuple.Qt]
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha⟩
    rw [finalComp_toRankTupleLocal_sets_apply] at ha
    have haM : a.val < (mergedSlices nba s x dec σs i).length :=
      lt_of_lt_of_eq (lt_of_lt_of_eq a.isLt har) (normalize_length _)
    refine ⟨⟨a.val, lt_of_lt_of_eq a.isLt har⟩, ?_⟩
    change q ∈ ((normalize (mergedSlices nba s x dec σs i))[
      a.val]'(lt_of_lt_of_eq a.isLt har)).s
    rw [normalize_get_s _ a.val haM]
    exact ha
  · rintro ⟨a, ha⟩
    have haM : a.val < (mergedSlices nba s x dec σs i).length :=
      lt_of_lt_of_eq a.isLt (normalize_length _)
    refine ⟨⟨a.val, lt_of_lt_of_eq a.isLt har.symm⟩, ?_⟩
    rw [finalComp_toRankTupleLocal_sets_apply]
    change q ∈ ((mergedSlices nba s x dec σs i)[a.val]'haM).s
    rw [← normalize_get_s _ a.val haM]
    exact ha

/-- State-level `rankProfileOf` bridge for `finalComp` (normalized form). -/
lemma finalComp_rankProfileOf_bridge (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hnorm : normalize (finalComp nba s x dec σs i).toPreSlice
      = normalize (mergedSlices nba s x dec σs i))
    (hdj : ∀ a b : Fin (mergedSlices nba s x dec σs i).length, a ≠ b →
      Disjoint ((mergedSlices nba s x dec σs i).get a).s
        ((mergedSlices nba s x dec σs i).get b).s)
    (h1 : ∀ a b : Fin (normalize (mergedSlices nba s x dec σs i)).length, a ≠ b →
      Disjoint ((normalize (mergedSlices nba s x dec σs i)).get a).s
        ((normalize (mergedSlices nba s x dec σs i)).get b).s)
    (h2 : ∀ a b : Fin (normalize (mergedSlices nba s x dec σs i)).length, a ≠ b →
      ((normalize (mergedSlices nba s x dec σs i)).get a).r
        ≠ ((normalize (mergedSlices nba s x dec σs i)).get b).r)
    (h3 : ∀ a : Fin (normalize (mergedSlices nba s x dec σs i)).length,
      ((normalize (mergedSlices nba s x dec σs i)).get a).r
        < (normalize (mergedSlices nba s x dec σs i)).length)
    (q : Q) (hq1 : q ∈ ((finalComp nba s x dec σs i).toRankTupleLocal).Qt)
    (hq2 : q ∈ (preSliceToRankTupleNormalize (mergedSlices nba s x dec σs i) hdj).Qt) :
    ((finalComp nba s x dec σs i).toRankTupleLocal).rankProfileOf q hq1
      = (preSliceToRankTupleNormalize (mergedSlices nba s x dec σs i) hdj).rankProfileOf q hq2
          := by
  change ((finalComp nba s x dec σs i).toRankTupleLocal).rankProfileOf q hq1
      = (preSliceToRankTuple (normalize (mergedSlices nba s x dec σs i)) h1 h2 h3).rankProfileOf
          q hq2
  exact finalComp_rankProfileOf_bridge_raw nba s x dec σs i hnorm
    h1 h2 h3 q hq1 hq2

/-- **Case-B decomposition of `mergedSlices`.** Under `hsep`, the appended
    `Snew` entry forms its own last merged group. -/
lemma mergedSlices_eq_map_relabel_general (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hlen : 0 < (mPruneOf nba s x dec i).slice.length)
    (hprefix : 0 < (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := dec)).slice).length)
    (hsep : (((mPruneOf_slice_general_relabel nba s x dec i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hlen).restrictPrefix hprefix).grpMax + 1
      = (((mPruneOf_slice_general_relabel nba s x dec i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hlen).grp
          (⟨List.length (List.map (PreEntry.relabel
            (fun r => if s.poolSize ≤ r then r + s.offset i else r))
            (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
              (dec := dec)).slice), by
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_self _⟩))) :
    mergedSlices nba s x dec σs i
      = mergeSlice (List.map (PreEntry.relabel
        (fun r => if s.poolSize ≤ r then r + s.offset i else r))
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := dec)).slice)
          (((mPruneOf_slice_general_relabel nba s x dec i hpos hne hsub hneed) ▸
            σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
              (mGreen nba s x dec) hlen).restrictPrefix hprefix)
        ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
              (mStep nba s x).poolSize + i⟩] := by
  rw [mergedSlices_pos nba s x dec σs i hlen]
  rw [mergeSlice_transport
    (mPruneOf_slice_general_relabel nba s x dec i hpos hne hsub hneed) _]
  exact mergeSlice_restrict_last
    (((mPruneOf_slice_general_relabel nba s x dec i hpos hne hsub hneed) ▸
      σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hlen)) hprefix hsep

/-- **General `hcomp_toComponent_profile` (case B):** when the freshly-relocated
    `Snew` forms its own last merged group (`hsep`), the `hcomp` base profile of
    a run state `q` equals its `finalComp` profile — `relocate` does not worsen
    the run's profile.  Assembled from the state-level bridges
    (`hcomp_rankProfileOf_eq`, `finalComp_rankProfileOf_bridge`) and the
    state-level case-B composition (`rankProfileOf_decomp_map_relabel`). -/
lemma hcomp_toComponent_profile_of_sep (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (hprefix : 0 < (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice).length)
    (hsep : (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix).grpMax + 1
      = (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).grp
          (⟨List.length (List.map (PreEntry.relabel
            (fun r => if s.poolSize ≤ r then r + s.offset i else r))
            (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
              (dec := ambientDec Q)).slice), by
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_self _⟩)))
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (q : Q)
    (hq1 : q ∈ (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpecGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix))).Qt)
    (hq2 : q ∈ ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).Qt) :
    (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpecGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix))).rankProfileOf q hq1
      = ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2 := by
  have hdecomp := mergedSlices_eq_map_relabel_general nba s x (ambientDec Q) σs i
    hpos hne hsub hneed hlen hprefix hsep
  -- side conditions for the state-level case-B composition
  have hdj_m : ∀ a b : Fin (mergedSlices nba s x (ambientDec Q) σs i).length, a ≠ b →
      Disjoint ((mergedSlices nba s x (ambientDec Q) σs i).get a).s
        ((mergedSlices nba s x (ambientDec Q) σs i).get b).s :=
    pairwise_disjoint_fin _ (mergedSlices_pairwise_disjoint nba s x (ambientDec Q) σs i)
  have hbase_pair : ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
      hpos hne) x) (dec := ambientDec Q)).slice).Pairwise (fun a b => Disjoint a.s b.s) :=
    prune_slice_pairwise_disjoint _
      (step_pairwise_disjoint nba ((s.comps i).toComponent hpos hne) x)
  have hdj_rel : ∀ a b : Fin (mergeSlice (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice)
      (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix)).length, a ≠ b →
      Disjoint ((mergeSlice (List.map (PreEntry.relabel
        (fun r => if s.poolSize ≤ r then r + s.offset i else r))
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := ambientDec Q)).slice)
        (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
          σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
            (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix)).get a).s
        ((mergeSlice (List.map (PreEntry.relabel
          (fun r => if s.poolSize ≤ r then r + s.offset i else r))
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice)
          (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
            σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
              (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix)).get b).s :=
    pairwise_disjoint_fin _ (mergeSlice_pairwise_disjoint _
      (pairwise_disjoint_map_relabel _ _ hbase_pair))
  -- `settledSpecGeneral` is the restricted spec's `unrelabel` (proof-irrelevant)
  have hsg : settledSpecGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
      (by rw [List.length_map] at hprefix; exact hprefix)
      = (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix).unrelabel hmono hκ :=
    rfl
  -- rw [hsg] at hq1 ⊢
  let σr' := ((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
    σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
      (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix
  -- remaining side conditions
  have hinj_rel : ∀ a b : Fin (mergeSlice (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice) σr').length, a ≠ b →
      ((mergeSlice (List.map (PreEntry.relabel
        (fun r => if s.poolSize ≤ r then r + s.offset i else r))
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := ambientDec Q)).slice) σr').get a).r
        ≠ ((mergeSlice (List.map (PreEntry.relabel
          (fun r => if s.poolSize ≤ r then r + s.offset i else r))
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice) σr').get b).r :=
    inj_ranks_of_nodup _ (mergeSlice_ranks_nodup σr'
      (relabel_ranks_injective
        (prune_ranks_nodup _ (step_ranks_nodup_gen nba ((s.comps i).toComponent hpos hne) x))
        hmono))
  have hdj_base : ∀ a b : Fin (mergeSlice
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice (σr'.unrelabel hmono hκ)).length, a ≠ b →
      Disjoint ((mergeSlice
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := ambientDec Q)).slice (σr'.unrelabel hmono hκ)).get a).s
        ((mergeSlice
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice (σr'.unrelabel hmono hκ)).get b).s :=
    pairwise_disjoint_fin _ (mergeSlice_pairwise_disjoint _ hbase_pair)
  have hdisj : ∀ a : Fin (mergeSlice (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice) σr').length,
      Disjoint (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i)
        ((mergeSlice (List.map (PreEntry.relabel
          (fun r => if s.poolSize ≤ r then r + s.offset i else r))
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice) σr').get a).s :=
    Snew_disjoint_mergeSlice_baseRelabel nba s x (ambientDec Q) i hpos hne σr'
  have hbig_merge : ∀ e' ∈ mergeSlice (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice) σr',
      e'.r < (mStep nba s x).poolSize + i :=
    mergeSlice_ranks_lt_of_big
      (e := ⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
        (mStep nba s x).poolSize + i⟩) σr'
      (hbig_map_relabel_of_map_relabel (prune_slice_ranks_subset _) hbig)
  -- `Qt` memberships
  have hq_base : q ∈ (preSliceToRankTupleNormalize
      (mergeSlice (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := ambientDec Q)).slice (σr'.unrelabel hmono hκ)) hdj_base).Qt :=
    (hcomp_Qt_eq_preSlice nba ((s.comps i).toComponent hpos hne) x
      (σr'.unrelabel hmono hκ) hdj_base) ▸ hq1
  have hq_rel : q ∈ (preSliceToRankTupleNormalize
      (mergeSlice (List.map (PreEntry.relabel
        (fun r => if s.poolSize ≤ r then r + s.offset i else r))
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := ambientDec Q)).slice) σr') hdj_rel).Qt :=
    (Qt_map_relabel_merge σr' hmono hκ hdj_rel hdj_base).symm ▸ hq_base
  obtain ⟨j, hqj⟩ := exists_sets_of_mem_Qt _ hdj_rel q hq_rel
  have hq_m : q ∈ (preSliceToRankTupleNormalize
      (mergedSlices nba s x (ambientDec Q) σs i) hdj_m).Qt :=
    (finalComp_Qt_eq_preSlice nba s x (ambientDec Q) σs i hdj_m) ▸ hq2
  -- `hnorm` for the `finalComp` bridge
  have hmono_rs : ∀ a ∈ (mergedSlices nba s x (ambientDec Q) σs i).map (·.r),
      ∀ b ∈ (mergedSlices nba s x (ambientDec Q) σs i).map (·.r), a < b →
      rankShift (allRanks nba s x (ambientDec Q) σs) a
        < rankShift (allRanks nba s x (ambientDec Q) σs) b := by
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j', hj, hje⟩ := List.mem_iff_getElem.mp he
    subst hje
    exact rankShift_lt_of_lt_of_mem (mem_allRanks_get nba s x (ambientDec Q) σs i ⟨j', hj⟩) hab
  have hnorm : normalize (finalComp nba s x (ambientDec Q) σs i).toPreSlice
      = normalize (mergedSlices nba s x (ambientDec Q) σs i) := by
    rw [finalComp_toPreSlice_eq_map_relabel, normalize_map_relabel _ _ hmono_rs]
  -- the chain
  have h1 := hcomp_rankProfileOf_eq nba ((s.comps i).toComponent hpos hne) x
    (σr'.unrelabel hmono hκ) hdj_base q hq1 hq_base
  have h2 := (rankProfileOf_decomp_map_relabel hdecomp hmono hκ hdj_m hdj_rel hinj_rel
    hdisj hbig_merge hdj_base q j hqj hq_m hq_rel hq_base).symm
  have h3 := finalComp_rankProfileOf_bridge nba s x (ambientDec Q) σs i hnorm hdj_m
    (normalize_pairwise_disjoint_of _ hdj_m) (normalize_rank_ne_of _)
    (normalize_rank_lt_of _) q hq2 hq_m
  exact h1.trans (h2.trans h3.symm)

/-- **General `hcomp_toComponent_profile` (case A):** when the freshly-relocated
    `Snew` joins the top prefix group (`hjoin`), the `hcomp` base profile of a run
    state `q` equals its `finalComp` profile.  Case-A analogue of
    `hcomp_toComponent_profile_of_sep`, via `rankProfileOf_join_map_relabel`. -/
lemma hcomp_toComponent_profile_of_join (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (hprefix : 0 < (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice).length)
    (hjoin : (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).grp
          (⟨List.length (List.map (PreEntry.relabel
            (fun r => if s.poolSize ≤ r then r + s.offset i else r))
            (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
              (dec := ambientDec Q)).slice), by
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_self _⟩) : ℕ)
      = (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix).grpMax)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (q : Q)
    (hq1 : q ∈ (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpecGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix))).Qt)
    (hq2 : q ∈ ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).Qt) :
    (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpecGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix))).rankProfileOf q hq1
      = ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2 := by
  have hdecomp := mergedSlices_eq_mergeSlice_general nba s x (ambientDec Q) σs i
    hpos hne hsub hneed hlen
  let σg := ((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
    σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
      (mGreen nba s x (ambientDec Q)) hlen)
  let σr' := σg.restrictPrefix hprefix
  let bapp : PreSlice Q := (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice) ++
    [(⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
      (mStep nba s x).poolSize + i⟩ : PreEntry Q)]
  have hdj_m : ∀ a b : Fin (mergedSlices nba s x (ambientDec Q) σs i).length, a ≠ b →
      Disjoint ((mergedSlices nba s x (ambientDec Q) σs i).get a).s
        ((mergedSlices nba s x (ambientDec Q) σs i).get b).s :=
    pairwise_disjoint_fin _ (mergedSlices_pairwise_disjoint nba s x (ambientDec Q) σs i)
  have hbase_pair : ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
      hpos hne) x) (dec := ambientDec Q)).slice).Pairwise (fun a b => Disjoint a.s b.s) :=
    prune_slice_pairwise_disjoint _
      (step_pairwise_disjoint nba ((s.comps i).toComponent hpos hne) x)
  have hdj_rel : ∀ a b : Fin (mergeSlice (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice) σr').length, a ≠ b →
      Disjoint ((mergeSlice (List.map (PreEntry.relabel
        (fun r => if s.poolSize ≤ r then r + s.offset i else r))
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := ambientDec Q)).slice) σr').get a).s
        ((mergeSlice (List.map (PreEntry.relabel
          (fun r => if s.poolSize ≤ r then r + s.offset i else r))
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice) σr').get b).s :=
    pairwise_disjoint_fin _ (mergeSlice_pairwise_disjoint _
      (pairwise_disjoint_map_relabel _ _ hbase_pair))
  have hsg : settledSpecGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
      (by rw [List.length_map] at hprefix; exact hprefix)
      = σr'.unrelabel hmono hκ := rfl
  have hinj_rel : ∀ a b : Fin (mergeSlice (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice) σr').length, a ≠ b →
      ((mergeSlice (List.map (PreEntry.relabel
        (fun r => if s.poolSize ≤ r then r + s.offset i else r))
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := ambientDec Q)).slice) σr').get a).r
        ≠ ((mergeSlice (List.map (PreEntry.relabel
          (fun r => if s.poolSize ≤ r then r + s.offset i else r))
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice) σr').get b).r :=
    inj_ranks_of_nodup _ (mergeSlice_ranks_nodup σr'
      (relabel_ranks_injective
        (prune_ranks_nodup _ (step_ranks_nodup_gen nba ((s.comps i).toComponent hpos hne) x))
        hmono))
  have hdj_base : ∀ a b : Fin (mergeSlice
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice (σr'.unrelabel hmono hκ)).length, a ≠ b →
      Disjoint ((mergeSlice
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := ambientDec Q)).slice (σr'.unrelabel hmono hκ)).get a).s
        ((mergeSlice
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice (σr'.unrelabel hmono hκ)).get b).s :=
    pairwise_disjoint_fin _ (mergeSlice_pairwise_disjoint _ hbase_pair)
  have hbig_merge : ∀ e' ∈ List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice,
      e'.r < (mStep nba s x).poolSize + i :=
    hbig_map_relabel_of_map_relabel (prune_slice_ranks_subset _) hbig
  have hinj :=
    ranks_injective_append_of_lt
      (e := ⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
        (mStep nba s x).poolSize + i⟩)
      (relabel_ranks_injective
        (prune_ranks_nodup _ (step_ranks_nodup_gen nba ((s.comps i).toComponent hpos hne) x))
        hmono)
      (hbig_map_relabel_of_map_relabel (prune_slice_ranks_subset _) hbig)
  have hlen_join : (mergeSlice bapp σg).length
      = (mergeSlice (List.map (PreEntry.relabel
        (fun r => if s.poolSize ≤ r then r + s.offset i else r))
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := ambientDec Q)).slice) σr').length := by
    have h := congrArg List.length (mergeSlice_ranks_eq_of_join σg hprefix hjoin hbig_merge)
    rwa [List.length_map, List.length_map] at h
  have hq_base : q ∈ (preSliceToRankTupleNormalize
      (mergeSlice (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := ambientDec Q)).slice (σr'.unrelabel hmono hκ)) hdj_base).Qt :=
    (hcomp_Qt_eq_preSlice nba ((s.comps i).toComponent hpos hne) x
      (σr'.unrelabel hmono hκ) hdj_base) ▸ hq1
  have hq_rel : q ∈ (preSliceToRankTupleNormalize
      (mergeSlice (List.map (PreEntry.relabel
        (fun r => if s.poolSize ≤ r then r + s.offset i else r))
        (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := ambientDec Q)).slice) σr') hdj_rel).Qt :=
    (Qt_map_relabel_merge σr' hmono hκ hdj_rel hdj_base).symm ▸ hq_base
  have hq_m : q ∈ (preSliceToRankTupleNormalize
      (mergedSlices nba s x (ambientDec Q) σs i) hdj_m).Qt :=
    (finalComp_Qt_eq_preSlice nba s x (ambientDec Q) σs i hdj_m) ▸ hq2
  obtain ⟨j, hqj⟩ := exists_sets_of_mem_Qt _ hdj_m q hq_m
  have hqne : q ∉ Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i := by
    intro hqS
    have hq_qt : q ∈ ((mStep nba s x).comps i).Qt := by
      obtain ⟨jr, hqj_rel⟩ := exists_sets_of_mem_Qt _ hdj_rel q hq_rel
      have hjl : (jr : ℕ) < (mergeSlice (List.map (PreEntry.relabel
          (fun r => if s.poolSize ≤ r then r + s.offset i else r))
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice) σr').length :=
        lt_of_lt_of_eq jr.isLt (normalize_length _)
      rw [preSliceToRankTupleNormalize_sets, List.get_eq_getElem,
        normalize_get_s _ jr.val hjl] at hqj_rel
      exact iUnion_baseRelabel_sets_subset_Qt nba s x (ambientDec Q) i hpos hne
        (mergeSlice_get_s_subset_iUnion σr' ⟨jr.val, hjl⟩ hqj_rel)
    exact Snew_subset_compl_Qt σ (mStep nba s x).comps _ i hqS hq_qt
  have hmono_rs : ∀ a ∈ (mergedSlices nba s x (ambientDec Q) σs i).map (·.r),
      ∀ b ∈ (mergedSlices nba s x (ambientDec Q) σs i).map (·.r), a < b →
      rankShift (allRanks nba s x (ambientDec Q) σs) a
        < rankShift (allRanks nba s x (ambientDec Q) σs) b := by
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j', hj, hje⟩ := List.mem_iff_getElem.mp he
    subst hje
    exact rankShift_lt_of_lt_of_mem (mem_allRanks_get nba s x (ambientDec Q) σs i ⟨j', hj⟩) hab
  have hnorm : normalize (finalComp nba s x (ambientDec Q) σs i).toPreSlice
      = normalize (mergedSlices nba s x (ambientDec Q) σs i) := by
    rw [finalComp_toPreSlice_eq_map_relabel, normalize_map_relabel _ _ hmono_rs]
  have h1 := hcomp_rankProfileOf_eq nba ((s.comps i).toComponent hpos hne) x
    (σr'.unrelabel hmono hκ) hdj_base q hq1 hq_base
  have h2 := (rankProfileOf_join_map_relabel hdecomp hprefix hmono hκ hdj_m hdj_rel hinj
    hjoin hbig_merge hlen_join hdj_base q hqne j hqj hq_m hq_rel hq_base).symm
  have h3 := finalComp_rankProfileOf_bridge nba s x (ambientDec Q) σs i hnorm hdj_m
    (normalize_pairwise_disjoint_of _ hdj_m) (normalize_rank_ne_of _)
    (normalize_rank_lt_of _) q hq2 hq_m
  exact h1.trans (h2.trans h3.symm)

/-- General local-dense successor bridge (case B): `hcomp` of `toComponentLocal`
    under `settledSpecLocalGeneral` has the same profile as `finalComp`'s local
    `RankTuple`.  Chains `hcomp_map_relabel_profile` with
    `hcomp_toComponent_profile_of_sep`. -/
lemma hcomp_toComponentLocal_profile_general_sep (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (hprefix : 0 < (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice).length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (hρ : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      localDenseRelabel ((s.comps i).toComponent hpos hne) a
        < localDenseRelabel ((s.comps i).toComponent hpos hne) b)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hsep : (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix).grpMax + 1
      = (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).grp
          (⟨List.length (List.map (PreEntry.relabel
            (fun r => if s.poolSize ≤ r then r + s.offset i else r))
            (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
              (dec := ambientDec Q)).slice), by
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_self _⟩)))
    (q : Q)
    (hq1 : q ∈ (hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)).Qt)
    (hq2 : q ∈ ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).Qt) :
    (hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)).rankProfileOf q hq1
      = ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2 := by
  let dec0 : ∀ t : Set Q, Decidable t.Nonempty := ambientDec Q
  let c : Component Q s.poolSize := (s.comps i).toComponent hpos hne
  let c' : Component Q s.poolSize := (s.comps i).toComponentLocal hpos hne
  let ρ : ℕ → ℕ := localDenseRelabel c
  let σ : MergeSpec ((prune (LeanNbadet.Determinize.step nba c x) (dec := dec0)).slice) k :=
    settledSpecGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
      (by rw [List.length_map] at hprefix; exact hprefix)
  let σ' : MergeSpec ((prune (LeanNbadet.Determinize.step nba c' x) (dec := dec0)).slice) (ρ
      k) :=
    settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
      (by rw [List.length_map] at hprefix; exact hprefix) hρ
  have h : ((prune (LeanNbadet.Determinize.step nba c' x) (dec := dec0)).slice)
      = ((prune (LeanNbadet.Determinize.step nba c x) (dec := dec0)).slice).map
          (PreEntry.relabel ρ) :=
    prune_slice_relabel_step nba s x i hpos hne
  have hσ' : σ' = h.symm ▸ σ.relabel ρ hρ := rfl
  have hρmg : ∀ a ∈ (mergeSlice ((prune (LeanNbadet.Determinize.step nba c x)
          (dec := dec0)).slice) σ).map (·.r),
      ∀ b ∈ (mergeSlice ((prune (LeanNbadet.Determinize.step nba c x)
          (dec := dec0)).slice) σ).map (·.r), a < b → ρ a < ρ b := by
    intro a ha b hb hab
    exact hρ a (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σ a ha)) b
      (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σ b hb)) hab
  have hMN : mergeNormSlice nba c' x σ' = mergeNormSlice nba c x σ := by
    rw [hσ']
    exact mergeNormSlice_map_relabel nba c c' x ρ h σ hρ hρmg
  have hqMid : q ∈ (hcomp nba c x σ).Qt :=
    (hcomp_Qt_eq_of_mergeNormSlice_eq nba c c' x σ σ' hMN) ▸ hq1
  exact (hcomp_map_relabel_profile nba c c' x ρ h σ hρ hρmg σ' hσ' q hq1 hqMid).trans
    (hcomp_toComponent_profile_of_sep nba s x σs i hpos hne hsub hneed hlen hprefix hsep
      hbig k hκ hmono q hqMid hq2)

/-- General local-dense successor bridge (case A): `hcomp` of `toComponentLocal`
    under `settledSpecLocalGeneral` has the same profile as `finalComp`'s local
    `RankTuple`.  Chains `hcomp_map_relabel_profile` with
    `hcomp_toComponent_profile_of_join`. -/
lemma hcomp_toComponentLocal_profile_general_join (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (hprefix : 0 < (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice).length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x (ambientDec Q))
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (hρ : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x)).slice).map (·.r), a < b →
      localDenseRelabel ((s.comps i).toComponent hpos hne) a
        < localDenseRelabel ((s.comps i).toComponent hpos hne) b)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hjoin : (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).grp
          (⟨List.length (List.map (PreEntry.relabel
            (fun r => if s.poolSize ≤ r then r + s.offset i else r))
            (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
              (dec := ambientDec Q)).slice), by
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_self _⟩) : ℕ)
      = (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix).grpMax)
    (q : Q)
    (hq1 : q ∈ (hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)).Qt)
    (hq2 : q ∈ ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).Qt) :
    (hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)).rankProfileOf q hq1
      = ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2 := by
  let dec0 : ∀ t : Set Q, Decidable t.Nonempty := ambientDec Q
  let c : Component Q s.poolSize := (s.comps i).toComponent hpos hne
  let c' : Component Q s.poolSize := (s.comps i).toComponentLocal hpos hne
  let ρ : ℕ → ℕ := localDenseRelabel c
  let σ : MergeSpec ((prune (LeanNbadet.Determinize.step nba c x) (dec := dec0)).slice) k :=
    settledSpecGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
      (by rw [List.length_map] at hprefix; exact hprefix)
  let σ' : MergeSpec ((prune (LeanNbadet.Determinize.step nba c' x) (dec := dec0)).slice) (ρ
      k) :=
    settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen k hκ hmono
      (by rw [List.length_map] at hprefix; exact hprefix) hρ
  have h : ((prune (LeanNbadet.Determinize.step nba c' x) (dec := dec0)).slice)
      = ((prune (LeanNbadet.Determinize.step nba c x) (dec := dec0)).slice).map
          (PreEntry.relabel ρ) :=
    prune_slice_relabel_step nba s x i hpos hne
  have hσ' : σ' = h.symm ▸ σ.relabel ρ hρ := rfl
  have hρmg : ∀ a ∈ (mergeSlice ((prune (LeanNbadet.Determinize.step nba c x)
          (dec := dec0)).slice) σ).map (·.r),
      ∀ b ∈ (mergeSlice ((prune (LeanNbadet.Determinize.step nba c x)
          (dec := dec0)).slice) σ).map (·.r), a < b → ρ a < ρ b := by
    intro a ha b hb hab
    exact hρ a (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σ a ha)) b
      (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σ b hb)) hab
  have hMN : mergeNormSlice nba c' x σ' = mergeNormSlice nba c x σ := by
    rw [hσ']
    exact mergeNormSlice_map_relabel nba c c' x ρ h σ hρ hρmg
  have hqMid : q ∈ (hcomp nba c x σ).Qt :=
    (hcomp_Qt_eq_of_mergeNormSlice_eq nba c c' x σ σ' hMN) ▸ hq1
  exact (hcomp_map_relabel_profile nba c c' x ρ h σ hρ hρmg σ' hσ' q hq1 hqMid).trans
    (hcomp_toComponent_profile_of_join nba s x σs i hpos hne hsub hneed hlen hprefix hjoin
      hbig k hκ hmono q hqMid hq2)

/-- General `profileLEk` brick (case B): `finalComp`'s local profile of a successor
    state `q` is `≤` (K-cut) the base local-dense profile of `p`.  Same shape as
    `profileLEk_finalComp` but with `settledSpecLocalGeneral` +
    `hcomp_toComponentLocal_profile_general_sep`. -/
lemma profileLEk_finalComp_general_sep (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (hprefix : 0 < (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice).length)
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
    (hsep : (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix).grpMax + 1
      = (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).grp
          (⟨List.length (List.map (PreEntry.relabel
            (fun r => if s.poolSize ≤ r then r + s.offset i else r))
            (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
              (dec := ambientDec Q)).slice), by
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_self _⟩)))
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
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen ks hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)).Qt)
    (hq2 : q ∈ ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).Qt) :
    profileLEk K
      (((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2)
      (rankProfile ((s.comps i).toComponentLocal hpos hne) p) := by
  have hmem' : q ∈ reducedSucc nba ((s.comps i).toComponentLocal hpos hne) p x :=
    reducedSucc_toComponentLocal nba (s.comps i) hpos hne p x ▸ hmem
  have hsp := step_profile_mono_spec nba ((s.comps i).toComponentLocal hpos hne) x
    (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen ks hκ hmono
      (by rw [List.length_map] at hprefix; exact hprefix) hρ)
    K hdom hkt p q hmem' hq_qt (fun _ => hquiet) hdensity hne'
  have hsp' : profileLEk K
      (((hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen ks hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)
        ).toRankTuple).rankProfileOf q hq_qt)
      (rankProfile ((s.comps i).toComponentLocal hpos hne) p) := by
    simpa only [Soundness.rankProfileOf_eq] using hsp
  have hcr' : ((hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen ks hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)
        ).toRankTuple).rankProfileOf q hq_qt
      = (((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2) :=
    hcomp_toComponentLocal_profile_general_sep nba s x σs i hpos hne hsub hneed hlen hprefix
      ks hκ hmono hρ hbig hsep q hq_qt hq2
  exact profileLEk_congr_left hcr' hsp'

/-- General `profileLEk` brick (case A): `finalComp`'s local profile of a successor
    state `q` is `≤` (K-cut) the base local-dense profile of `p`.  Same shape as
    `profileLEk_finalComp` but with `settledSpecLocalGeneral` +
    `hcomp_toComponentLocal_profile_general_join`. -/
lemma profileLEk_finalComp_general_join (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (hprefix : 0 < (List.map (PreEntry.relabel
      (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice).length)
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
    (hjoin : (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).grp
          (⟨List.length (List.map (PreEntry.relabel
            (fun r => if s.poolSize ≤ r then r + s.offset i else r))
            (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
              (dec := ambientDec Q)).slice), by
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_self _⟩) : ℕ)
      = (((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
        σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
          (mGreen nba s x (ambientDec Q)) hlen).restrictPrefix hprefix).grpMax)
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
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen ks hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)).Qt)
    (hq2 : q ∈ ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).Qt) :
    profileLEk K
      (((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2)
      (rankProfile ((s.comps i).toComponentLocal hpos hne) p) := by
  have hmem' : q ∈ reducedSucc nba ((s.comps i).toComponentLocal hpos hne) p x :=
    reducedSucc_toComponentLocal nba (s.comps i) hpos hne p x ▸ hmem
  have hsp := step_profile_mono_spec nba ((s.comps i).toComponentLocal hpos hne) x
    (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen ks hκ hmono
      (by rw [List.length_map] at hprefix; exact hprefix) hρ)
    K hdom hkt p q hmem' hq_qt (fun _ => hquiet) hdensity hne'
  have hsp' : profileLEk K
      (((hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen ks hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)
        ).toRankTuple).rankProfileOf q hq_qt)
      (rankProfile ((s.comps i).toComponentLocal hpos hne) p) := by
    simpa only [Soundness.rankProfileOf_eq] using hsp
  have hcr' : ((hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen ks hκ hmono
          (by rw [List.length_map] at hprefix; exact hprefix) hρ)
        ).toRankTuple).rankProfileOf q hq_qt
      = (((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).rankProfileOf q hq2) :=
    hcomp_toComponentLocal_profile_general_join nba s x σs i hpos hne hsub hneed hlen hprefix
      ks hκ hmono hρ hbig hjoin q hq_qt hq2
  exact profileLEk_congr_left hcr' hsp'

/-- **The run's successors survive the base merge:** a reduced successor of `c`
    under `x` lies in `hcomp`'s tracked set.  (`prune` drops only empty entries,
    so it preserves the successor union; `mergeSlice`/`normalize` preserve unions.) -/
lemma reducedSucc_subset_hcomp_Qt {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (LeanNbadet.Determinize.step nba c x)).slice t)
    (p : Fin c.arity) {q : Q} (hq : q ∈ LeanNbadet.Determinize.reducedSucc nba c p x) :
    q ∈ (hcomp nba c x σ).Qt := by
  have h2 : q ∈ ⋃ e ∈ LeanNbadet.Determinize.step nba c x, (e : PreEntry Q).s := by
    rw [LeanNbadet.Determinize.step]
    simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_range]
    by_cases hacc : q ∈ nba.accept
    · refine ⟨⟨LeanNbadet.Determinize.leftChild nba c p x, poolSize + p.val⟩, ?_, ?_⟩
      · exact ⟨p.val, p.isLt, by simp⟩
      · exact ⟨hq, hacc⟩
    · refine ⟨⟨LeanNbadet.Determinize.rightChild nba c p x, (c.rank p : ℕ)⟩, ?_, ?_⟩
      · exact ⟨p.val, p.isLt, by simp⟩
      · exact ⟨hq, hacc⟩
  have h3 := prune_preserves_union (LeanNbadet.Determinize.step nba c x) (q := q) h2
  have h4 := mergeSlice_union σ q h3
  have h5 := normalize_preserves_union
    (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ) q h4
  rw [RankTuple.Qt]
  simp only [Set.mem_iUnion, List.mem_iff_getElem] at h5 ⊢
  obtain ⟨e, ⟨i, hi, he⟩, hqe⟩ := h5
  subst he
  refine ⟨⟨i, hi⟩, ?_⟩
  change q ∈ ((normalize (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice σ))[
    i]'hi).s
  exact hqe

/-- **Pruned ranks are dense below `k` (below-`k` variant):** if every `v < k` is a
    rank of `c`, then every `v < k` occurs in the pruned step's ranks.  Unlike
    `pruned_ranks_dense_of_lt_k`, only density up to `k` is required (modular
    `toComponentLocal` has a rank gap above the cut). -/
lemma pruned_ranks_dense_of_lt_k_below {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (hdom : k ≤ (prune (LeanNbadet.Determinize.step nba c x)).domRank)
    (hsurj : ∀ v : ℕ, v < k → ∃ j : Fin c.arity, (c.rank j : ℕ) = v) :
    ∀ v : ℕ, v < k → v ∈ (prune (LeanNbadet.Determinize.step nba c x)).slice.map (·.r) := by
  intro v hv
  obtain ⟨j, hj⟩ := hsurj v hv
  have hjk : (c.rank j : ℕ) < k := by rw [hj]; omega
  obtain ⟨idx, hidx, _, hidx_r⟩ := rc_survives_position_exact nba c x k j hdom hjk
  exact List.mem_map.mpr ⟨(prune (LeanNbadet.Determinize.step nba c x)).slice.get ⟨idx, hidx⟩,
    List.get_mem _ ⟨idx, hidx⟩, hidx_r.trans hj⟩

/-- **`rankShift` is onto `0..length-1`** on a `Nodup` rank list: every value below
    the length occurs as `rankShift ranks r` for some `r ∈ ranks`. -/
lemma rankShift_surj {ranks : List ℕ} (hnodup : ranks.Nodup) :
    ∀ v < ranks.length, ∃ r ∈ ranks, rankShift ranks r = v := by
  intro v hv
  have hcard_ts : ranks.toFinset.card = ranks.length := List.toFinset_card_of_nodup hnodup
  have hinj : Set.InjOn (rankShift ranks) ↑ranks.toFinset := by
    intro a ha b hb h
    exact rankShift_inj_of_mem (by simpa using ha) (by simpa using hb) h
  have hcard_img : ((ranks.toFinset).image (rankShift ranks)).card = ranks.length := by
    rw [Finset.card_image_of_injOn hinj, hcard_ts]
  have hsub : (ranks.toFinset).image (rankShift ranks) ⊆ Finset.range ranks.length := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (rankShift_lt_length (by simpa using hr))
  have heq : (ranks.toFinset).image (rankShift ranks) = Finset.range ranks.length := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, hcard_img]
  have hmem : v ∈ (ranks.toFinset).image (rankShift ranks) := by
    rw [heq]; exact Finset.mem_range.mpr hv
  obtain ⟨r, hr, hrv⟩ := Finset.mem_image.mp hmem
  exact ⟨r, by simpa using hr, hrv⟩

/-- **`toComponentLocal`'s ranks are exactly `0..arity-1`** (density/surjectivity):
    every value below the arity is the local-dense rank of some position. -/
lemma toComponentLocal_rank_surj {poolSize : ℕ} (c : MComponent Q poolSize)
    (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    ∀ v : ℕ, v < (c.toComponentLocal hpos hne).arity →
      ∃ j : Fin (c.toComponentLocal hpos hne).arity,
        ((c.toComponentLocal hpos hne).rank j : ℕ) = v := by
  intro v hv
  have hnodup : (c.toPreSlice.map (·.r)).Nodup := toPreSlice_ranks_nodup c
  have hv' : v < (c.toPreSlice.map (·.r)).length := by
    rw [List.length_map, MComponent.toPreSlice_length]; exact hv
  obtain ⟨r, hr, hrv⟩ := rankShift_surj hnodup v hv'
  obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hr
  have hi' : i < c.toPreSlice.length := by rwa [List.length_map] at hi
  have hri : (c.toPreSlice[i]'hi').r = r := by
    rw [← List.getElem_map (f := (·.r)) (l := c.toPreSlice)]
    exact hir
  have hi'' : i < c.arity := by rw [← MComponent.toPreSlice_length c]; exact hi'
  have hrank : (c.rank ⟨i, hi''⟩).val = r := by
    rw [show (c.rank ⟨i, hi''⟩).val = (c.toPreSlice[i]'hi').r from by
      rw [toPreSlice_getElem]]
    exact hri
  refine ⟨⟨i, hi''⟩, ?_⟩
  change rankShift (c.toPreSlice.map (·.r)) ((c.rank ⟨i, hi''⟩).val) = v
  rw [hrank]; exact hrv
/-- **Modular densification (`hquiet` + `hdensity`):** below the cut `K`, the
    pruned step's ranks are dense, because `toComponentLocal`'s ranks are exactly
    `0..arity-1` (`toComponentLocal_rank_surj`) and `pruned_ranks_dense_of_lt_k`
    turns rank density below `domRank` into pruned-step rank density. -/
lemma hquiet_hdensity_of_domRank {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : MComponent Q poolSize) (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty)
    (x : Symbol) (K : ℕ)
    (hdom : K ≤ (prune (LeanNbadet.Determinize.step nba
      (c.toComponentLocal hpos hne) x)).domRank)
    (hk_arity : K ≤ (c.toComponentLocal hpos hne).arity) :
    (∀ v : ℕ, v < K → v ∈ (prune (LeanNbadet.Determinize.step nba
        (c.toComponentLocal hpos hne) x)).slice.map (·.r))
    ∧ (∀ (j : Fin (c.toComponentLocal hpos hne).arity),
        ((c.toComponentLocal hpos hne).rank j : ℕ) < K →
        ∀ v : ℕ, v < ((c.toComponentLocal hpos hne).rank j : ℕ) →
          v ∈ (prune (LeanNbadet.Determinize.step nba
            (c.toComponentLocal hpos hne) x)).slice.map (·.r)) := by
  have hq := pruned_ranks_dense_of_lt_k nba (c.toComponentLocal hpos hne) x K hdom hk_arity
    (toComponentLocal_rank_surj c hpos hne)
  exact ⟨hq, fun j hj v hv => hq v (by omega)⟩

/-- **`profileAt` at `n+1` is the `finalComp` local profile:** the run state
    `u (n+1)` in tuple `i` has the rank-profile of `finalComp`'s local-dense
    `RankTuple`.  (`mRun_succ` + `mTransition.comps`.) -/
lemma profileAt_succ_eq_finalComp (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    profileAt nba σ σs dec w u i hstart hrun hprt (n + 1)
      = RankTuple.rankProfileOf
          (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTupleLocal
          (u (n + 1))
          (by rw [MComponent.toRankTupleLocal_Qt]
              have h := (mRun_tracks nba σ σs dec hstart hrun).2 (n + 1) i (hprt (n + 1))
              rwa [mRun_succ] at h) := by
  unfold profileAt
  rfl

lemma hstep_mono_general (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ)
    (hpos : 0 < ((mState nba σ σs w n).comps i).arity)
    (hne : ∀ j, (((mState nba σ σs w n).comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba (mState nba σ σs w n) (w n)).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba (mState nba σ σs w n) (w n)).comps i)ᶜ)
    (hneed : (Relocate.Snew σ (mStep nba (mState nba σ σs w n) (w n)).comps
      (nba.setImage (mState nba σ σs w n).buffer (w n)) i).Nonempty)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba
        (((mState nba σ σs w n).comps i).toComponent hpos hne) (w n)).map
        (PreEntry.relabel (fun r => if (mState nba σ σs w n).poolSize ≤ r then r + (mState nba σ
            σs w n).offset i else r)),
        e.r < (mStep nba (mState nba σ σs w n) (w n)).poolSize + i)
    (hlen : 0 < (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).slice.length)
    (hprefix : 0 < (List.map (PreEntry.relabel (fun r => if (mState nba σ σs w n).poolSize ≤ r
        then r + (mState nba σ σs w n).offset i else r))
      (prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps i).toComponent hpos
          hne) (w n)) (dec := ambientDec Q)).slice).length)
    (ks : ℕ) (hκ : (fun r => if (mState nba σ σs w n).poolSize ≤ r then r + (mState nba σ σs w
        n).offset i else r) ks = mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hmono : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent hpos hne) (w n))).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
          i).toComponent hpos hne) (w n))).slice).map (·.r), a < b → (fun r => if (mState nba σ
              σs w n).poolSize ≤ r then r + (mState nba σ σs w n).offset i else r) a < (fun r =>
              if (mState nba σ σs w n).poolSize ≤ r then r + (mState nba σ σs w n).offset i else
              r) b)
    (hρ : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent hpos hne) (w n))).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
          i).toComponent hpos hne) (w n))).slice).map (·.r), a < b → localDenseRelabel (((mState
              nba σ σs w n).comps i).toComponent hpos hne) a < localDenseRelabel (((mState nba σ
              σs w n).comps i).toComponent hpos hne) b)
    (K : ℕ)
    (hdom : K ≤ (prune (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponentLocal hpos hne) (w n))).domRank)
    (hk_arity : K ≤ (((mState nba σ σs w n).comps i).toComponentLocal hpos hne).arity)
    (hkt : K ≤ localDenseRelabel (((mState nba σ σs w n).comps i).toComponent hpos hne) ks)
    (hne' : 0 < (prune (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponentLocal hpos hne) (w n))).slice.length) :
    ∀ p : Fin (((mState nba σ σs w n).comps i)).arity,
      u (n + 1) ∈ MComponent.reducedSucc nba
        ((mState nba σ σs w n).comps i) p (w n) →
      profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (n + 1))
        (RankTuple.rankProfile
          ((mState nba σ σs w n).comps i).toRankTupleLocal p) := by
  intro p hp
  let s := mRun nba σs (ambientDec Q) (mInit nba σ) w n
  let x := w n
  let q := u (n + 1)
  have hq2 : q ∈ ((finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal).Qt := by
    rw [MComponent.toRankTupleLocal_Qt]
    have h := (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 (n + 1) i (hprt (n + 1))
    rwa [mRun_succ] at h
  have hq_qt : q ∈ (hcomp nba ((s.comps i).toComponentLocal hpos hne) x
      (settledSpecLocalGeneral nba s x σs i hpos hne hsub hneed hlen ks hκ hmono
        (by rw [List.length_map] at hprefix; exact hprefix) hρ)).Qt :=
    reducedSucc_subset_hcomp_Qt nba ((s.comps i).toComponentLocal hpos hne) x _
      p (reducedSucc_toComponentLocal nba (s.comps i) hpos hne p x ▸ hp)
  obtain ⟨hquiet, hdensity⟩ :=
    hquiet_hdensity_of_domRank nba (s.comps i) hpos hne x K hdom hk_arity
  have hfinal : profileLEk K
      (RankTuple.rankProfileOf (finalComp nba s x (ambientDec Q) σs i).toRankTupleLocal q hq2)
      (Soundness.rankProfile ((s.comps i).toComponentLocal hpos hne) p) := by
    let σg := ((mPruneOf_slice_general_relabel nba s x (ambientDec Q) i hpos hne hsub hneed) ▸
      σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
        (mGreen nba s x (ambientDec Q)) hlen)
    have hgap := grp_last_gap σg hprefix
      (⟨List.length (List.map (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i
          else r))
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice),
         by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _⟩) (by simp)
    have hcase : (σg.grp (⟨List.length (List.map (PreEntry.relabel (fun r => if s.poolSize ≤ r
        then r + s.offset i else r))
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice),
         by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _⟩) : ℕ) =
             (σg.restrictPrefix hprefix).grpMax
        ∨ (σg.restrictPrefix hprefix).grpMax + 1 = (σg.grp (⟨List.length (List.map
            (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))
          (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := ambientDec Q)).slice),
         by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _⟩) : ℕ) := by
      omega
    rcases hcase with hj | hs
    · exact profileLEk_finalComp_general_join nba s x σs i hpos hne hsub hneed hbig hlen
        hprefix ks hκ hmono hρ hj K hdom hkt hquiet hdensity hne' p q hp hq_qt hq2
    · exact profileLEk_finalComp_general_sep nba s x σs i hpos hne hsub hneed hbig hlen
        hprefix ks hκ hmono hρ hs K hdom hkt hquiet hdensity hne' p q hp hq_qt hq2
  rw [profileAt_succ_eq_finalComp nba σ σs (ambientDec Q) w u i hstart hrun hprt n]
  have hR : RankTuple.rankProfile (s.comps i).toRankTupleLocal p
      = Soundness.rankProfile ((s.comps i).toComponentLocal hpos hne) p :=
    (Soundness.rankProfile_eq ((s.comps i).toComponentLocal hpos hne) p).symm
  rw [hR]
  exact hfinal


end LeanNbadet.Determinize
