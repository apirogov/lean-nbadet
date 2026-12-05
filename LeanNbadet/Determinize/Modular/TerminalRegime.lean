/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileMono
public import LeanNbadet.Determinize.Correctness.Soundness.ProfileMono

/-!
# Modular terminal-regime assembly (M5 Layer 3)

Assembly module for the `hstep_mono` brick: it composes the base pipeline's
`step_profile_mono_spec` with the full successor correspondence
(`hcomp_toComponentLocal_profile`) to bound the modular successor tuple's
rank-profile by the predecessor position's local-dense profile.

The final composition uses the `Soundness`/`RankTuple` profile-API bridges from
`Modular/ProfileMono.lean`, and the forms are chosen so the dependent defeq
checks stay cheap (default heartbeat limit).  It is a shared profile-analysis
module imported by `ProfileMonoReloc`, `GlobalProfileMono`, `GoodSet`, and
`Correctness`.

Thesis references: `opt:216–273`, `det:1348–1372`.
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

/-- Appending a non-empty entry to the right prepends it to the pruned
    `sliceRev` (it is walked last and emitted last).  This is the non-empty
    analogue of `prune_snoc_empty_slice_green`, needed for the relocated `Snew`
    set in the terminal regime. -/
lemma pruneWalk_append_nonempty_sliceRev (ps : PreSlice Q) (e : PreEntry Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (hne : e.s.Nonempty) :
    ∀ (held : Option (PreEntry Q)) (trailing : List ℕ) (acc : PruneWalkResult Q),
      (pruneWalk (ps ++ [e]) held trailing acc).sliceRev
        = e :: (pruneWalk ps held trailing acc).sliceRev := by
  induction ps with
  | nil =>
    intro held trailing acc
    cases held with
    | none => simp [pruneWalk, hne, List.minD]
    | some h => simp [pruneWalk, hne, List.minD]
  | cons a rest ih =>
    intro held trailing acc
    by_cases ha : a.s.Nonempty
    · simp only [List.cons_append, pruneWalk, ite_eq_left ha]
      cases held with
      | none => exact ih (some a) [] _
      | some h => exact ih (some a) [] _
    · simp only [List.cons_append, pruneWalk, ite_eq_right ha]
      exact ih held (a.r :: trailing) _

/-- Appending a non-empty entry to the right adds it at the end of the pruned
    slice (no rank consolidation, since it is walked last). -/
lemma prune_snoc_nonempty_slice (ps : PreSlice Q) (e : PreEntry Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (hne : e.s.Nonempty) :
    (prune (ps ++ [e])).slice = (prune ps).slice ++ [e] := by
  rw [prune_slice, prune_slice,
    pruneWalk_append_nonempty_sliceRev ps e hne none [] ⟨[], [], []⟩,
    List.reverse_cons]

/-- Appending a rank above `v` does not change `rankShift` at `v` (so the
    local-dense rank of an existing position is unchanged by a fresh max-rank
    `Snew` entry). -/
lemma rankShift_append_of_lt {l : List ℕ} {r v : ℕ} (hvr : v < r) :
    rankShift (l ++ [r]) v = rankShift l v := by
  simp only [rankShift, List.filter_append, List.length_append]
  have hnil : List.filter (fun x => decide (x < v)) [r] = [] := by
    simp [show ¬ r < v by omega]
  rw [hnil, List.length_nil, Nat.add_zero]

/-- Extensionality for `PreEntry` (no global `@[ext]`). -/
private lemma preEntry_ext {a b : PreEntry Q} (hs : a.s = b.s) (hr : a.r = b.r) : a = b := by
  cases a; cases b; simp_all

/-- `normalize` appends a fresh above-all entry at the end, keeping all earlier
    positions' dense ranks. -/
lemma normalize_append_of_lt (ps : PreSlice Q) (e : PreEntry Q)
    (hnodup : (ps.map (·.r)).Nodup)
    (hbig : ∀ e' ∈ ps, e'.r < e.r) :
    normalize (ps ++ [e]) = normalize ps ++ [⟨e.s, ps.length⟩] := by
  have hps_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r := ranks_injective_of_map_nodup hnodup
  have hext_nodup : ((ps ++ [e]).map (·.r)).Nodup := by
    rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨hnodup, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp ha
    have := hbig e' he'
    omega
  have hext_inj : ∀ (a b : ℕ) (ha : a < (ps ++ [e]).length) (hb : b < (ps ++ [e]).length),
      a ≠ b → ((ps ++ [e])[a]'ha).r ≠ ((ps ++ [e])[b]'hb).r :=
    ranks_injective_of_map_nodup hext_nodup
  have hget : (ps ++ [e])[ps.length]'(by simp [List.length_append]) = e := by
    rw [List.getElem_append_right (le_refl ps.length)]
    simp
  apply List.ext_getElem
  · rw [List.length_append, normalize_length, normalize_length]; simp
  · intro i h1 h2
    by_cases hi : i < ps.length
    · have hright : (normalize ps ++ [⟨e.s, ps.length⟩])[i]'
          (by simp [List.length_append, normalize_length]; omega) =
            (normalize ps)[i]'(by rw [normalize_length]; exact hi) :=
        List.getElem_append_left (by rw [normalize_length]; exact hi)
      have hleft : (ps ++ [e])[i]'(by simp [List.length_append]; omega) = ps[i]'hi :=
        List.getElem_append_left hi
      rw [hright]
      refine preEntry_ext ?_ ?_
      · rw [normalize_get_s (ps ++ [e]) i (by simp [List.length_append]; omega),
          normalize_get_s ps i hi]
        exact congrArg PreEntry.s hleft
      · rw [normalize_dense_rank_eq_count (ps ++ [e]) hext_inj i
            (by simp [List.length_append]; omega),
          normalize_dense_rank_eq_count ps hps_inj i hi]
        rw [hleft, List.filter_append]
        have hnot : List.filter (fun x => x.r < (ps[i]'hi).r) [e] = [] := by
          simp [show ¬ e.r < (ps[i]'hi).r by
            have := hbig _ (List.getElem_mem hi); omega]
        rw [hnot, List.append_nil]
    · have hip : i = ps.length := by
        simp only [normalize_length, List.length_append, List.length_cons,
          List.length_nil] at h1
        omega
      subst hip
      have hR : (normalize ps ++ [⟨e.s, ps.length⟩])[ps.length]'
          (by simp [List.length_append, normalize_length]) = ⟨e.s, ps.length⟩ := by
        rw [List.getElem_append_right (by rw [normalize_length])]
        simp
      rw [hR]
      refine preEntry_ext ?_ ?_
      · rw [normalize_get_s (ps ++ [e]) ps.length (by simp [List.length_append]), hget]
      · rw [normalize_dense_rank_eq_count (ps ++ [e]) hext_inj ps.length
          (by simp [List.length_append]), hget, List.filter_append]
        have hfil : List.filter (fun x => x.r < e.r) ps = ps :=
          List.filter_eq_self.mpr (fun a ha => decide_eq_true (hbig a ha))
        have hnil : List.filter (fun x => x.r < e.r) [e] = [] := by simp
        rw [hfil, hnil, List.append_nil]

namespace RankTuple

/-- Extend a rank tuple by a new last position of maximal rank. -/
noncomputable def snoc {poolSize : ℕ} (T : RankTuple Q poolSize) (s : Set Q)
    (r : Fin (poolSize + 1)) (hdisj : Disjoint s T.Qt)
    (hmax : ∀ i, (T.rank i).val < r.val) : RankTuple Q (poolSize + 1) where
  arity := T.arity + 1
  sets := Fin.lastCases s T.sets
  rank := Fin.lastCases r (fun i => Fin.castLE (Nat.le_succ poolSize) (T.rank i))
  rank_injective := by
    intro j k h
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => rfl
      | cast k' =>
        exfalso
        have hv : r.val = (T.rank k').val := by simpa using congrArg Fin.val h
        have := hmax k'
        omega
    | cast j' =>
      cases k using Fin.lastCases with
      | last =>
        exfalso
        have hv : (T.rank j').val = r.val := by simpa using congrArg Fin.val h
        have := hmax j'
        omega
      | cast k' =>
        have hv : (T.rank j').val = (T.rank k').val := by simpa using congrArg Fin.val h
        rw [T.rank_injective (Fin.ext hv)]
  disjoint := by
    intro j k hjk
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => exact absurd rfl hjk
      | cast k' =>
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact hdisj.mono_right (Set.subset_iUnion (fun i => T.sets i) k')
    | cast j' =>
      cases k using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact (hdisj.mono_right (Set.subset_iUnion (fun i => T.sets i) j')).symm
      | cast k' =>
        simp only [Fin.lastCases_castSucc]
        exact T.disjoint j' k' (fun hh => hjk (by rw [hh]))

@[simp] lemma snoc_sets_castSucc {poolSize : ℕ} (T : RankTuple Q poolSize) (s : Set Q)
    (r : Fin (poolSize + 1)) (hdisj : Disjoint s T.Qt)
    (hmax : ∀ i, (T.rank i).val < r.val) (i : Fin T.arity) :
    (T.snoc s r hdisj hmax).sets (Fin.castSucc i) = T.sets i := by
  simp [snoc]

@[simp] lemma snoc_rank_castSucc {poolSize : ℕ} (T : RankTuple Q poolSize) (s : Set Q)
    (r : Fin (poolSize + 1)) (hdisj : Disjoint s T.Qt)
    (hmax : ∀ i, (T.rank i).val < r.val) (i : Fin T.arity) :
    (T.snoc s r hdisj hmax).rank (Fin.castSucc i)
      = Fin.castLE (Nat.le_succ poolSize) (T.rank i) := by
  simp [snoc]

@[simp] lemma snoc_sets_last {poolSize : ℕ} (T : RankTuple Q poolSize) (s : Set Q)
    (r : Fin (poolSize + 1)) (hdisj : Disjoint s T.Qt)
    (hmax : ∀ i, (T.rank i).val < r.val) :
    (T.snoc s r hdisj hmax).sets (Fin.last T.arity) = s := by
  simp [snoc]

@[simp] lemma snoc_rank_last {poolSize : ℕ} (T : RankTuple Q poolSize) (s : Set Q)
    (r : Fin (poolSize + 1)) (hdisj : Disjoint s T.Qt)
    (hmax : ∀ i, (T.rank i).val < r.val) :
    (T.snoc s r hdisj hmax).rank (Fin.last T.arity) = r := by
  simp [snoc]

/-- **`RankTuple` equality with `snoc` from field data:** if `T'` has one more
    position than `T`, with the same prefix `sets`/`rank`s and the fresh last
    position, then `T' = T.snoc …`.  Stated with `Fin.cast` so it applies to
    arities that agree only propositionally. -/
lemma eq_snoc_of_fields {poolSize : ℕ} (T : RankTuple Q poolSize)
    (T' : RankTuple Q (poolSize + 1)) (s : Set Q)
    (r : Fin (poolSize + 1)) (harity : T'.arity = T.arity + 1)
    (hsets : ∀ i : Fin T.arity, T'.sets (Fin.cast harity.symm (Fin.castSucc i)) = T.sets i)
    (hsets_last : T'.sets (Fin.cast harity.symm (Fin.last T.arity)) = s)
    (hrank : ∀ i : Fin T.arity,
      T'.rank (Fin.cast harity.symm (Fin.castSucc i))
        = Fin.castLE (Nat.le_succ poolSize) (T.rank i))
    (hrank_last : T'.rank (Fin.cast harity.symm (Fin.last T.arity)) = r)
    (hdisj : Disjoint s T.Qt) (hmax : ∀ i, (T.rank i).val < r.val) :
    T' = T.snoc s r hdisj hmax := by
  have harity' : T'.arity = (T.snoc s r hdisj hmax).arity := harity
  refine RankTuple.ext harity ?_ ?_
  · rw [Fin.heq_fun_iff harity']
    intro i
    by_cases hip : (i : ℕ) < T.arity
    · have hi : i = Fin.cast harity.symm (Fin.castSucc (⟨(i : ℕ), hip⟩ : Fin T.arity)) :=
        Fin.ext (by simp)
      rw [hi, hsets]
      rw [show (⟨↑(Fin.cast harity.symm (Fin.castSucc (⟨(i : ℕ), hip⟩ : Fin T.arity))), by
          omega⟩ :
          Fin (T.snoc s r hdisj hmax).arity)
          = Fin.castSucc (⟨(i : ℕ), hip⟩ : Fin T.arity) from Fin.ext (by simp),
              snoc_sets_castSucc]
    · have hival : (i : ℕ) = T.arity := by have := i.isLt; omega
      have hi : i = Fin.cast harity.symm (Fin.last T.arity) := Fin.ext (by simp [hival])
      rw [hi, hsets_last]
      rw [show (⟨↑(Fin.cast harity.symm (Fin.last T.arity)), by omega⟩ :
          Fin (T.snoc s r hdisj hmax).arity)
          = Fin.last T.arity from Fin.ext (by simp), snoc_sets_last]
  · rw [Fin.heq_fun_iff harity']
    intro i
    by_cases hip : (i : ℕ) < T.arity
    · have hi : i = Fin.cast harity.symm (Fin.castSucc (⟨(i : ℕ), hip⟩ : Fin T.arity)) :=
        Fin.ext (by simp)
      rw [hi, hrank]
      rw [show (⟨↑(Fin.cast harity.symm (Fin.castSucc (⟨(i : ℕ), hip⟩ : Fin T.arity))), by
          omega⟩ :
          Fin (T.snoc s r hdisj hmax).arity)
          = Fin.castSucc (⟨(i : ℕ), hip⟩ : Fin T.arity) from Fin.ext (by simp),
              snoc_rank_castSucc]
    · have hival : (i : ℕ) = T.arity := by have := i.isLt; omega
      have hi : i = Fin.cast harity.symm (Fin.last T.arity) := Fin.ext (by simp [hival])
      rw [hi, hrank_last]
      rw [show (⟨↑(Fin.cast harity.symm (Fin.last T.arity)), by omega⟩ :
          Fin (T.snoc s r hdisj hmax).arity)
          = Fin.last T.arity from Fin.ext (by simp), snoc_rank_last]

/-- Appending a max-rank position does not change `parent` of earlier positions. -/
lemma snoc_parent {poolSize : ℕ} (T : RankTuple Q poolSize) (s : Set Q)
    (r : Fin (poolSize + 1)) (hdisj : Disjoint s T.Qt)
    (hmax : ∀ i, (T.rank i).val < r.val) (i : Fin T.arity) :
    (T.snoc s r hdisj hmax).parent (Fin.castSucc i)
      = Option.map Fin.castSucc (T.parent i) := by
  cases h2 : T.parent i with
  | none =>
    rw [Option.map_none]
    by_contra hne
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists.mp hne
    have hlt : (Fin.castSucc i : Fin (T.arity + 1)) < j' := parent_right_of _ hj'.symm
    have hr : (T.snoc s r hdisj hmax).rank j'
        < (T.snoc s r hdisj hmax).rank (Fin.castSucc i) :=
      parent_rank_lt (T.snoc s r hdisj hmax) hj'.symm
    rw [snoc_rank_castSucc] at hr
    cases j' using Fin.lastCases with
    | last =>
      have := hmax i
      simp only [snoc, Fin.lastCases_last] at hr
      rw [Fin.lt_def] at hr
      simp only [Fin.val_castLE] at hr
      omega
    | cast j =>
      have hlt2 : (i : ℕ) < (j : ℕ) := by simpa using hlt
      have := parent_none_no_smaller T h2 hlt2
      simp only [snoc, Fin.lastCases_castSucc] at hr
      rw [Fin.lt_def] at hr
      simp only [Fin.val_castLE] at hr
      omega
  | some p =>
    rw [Option.map_some]
    apply parent_eq_some
    · simp only [Fin.val_castSucc]; exact parent_right_of T h2
    · rw [snoc_rank_castSucc, snoc_rank_castSucc]; exact parent_rank_lt T h2
    · intro k' hk1 hk2
      rw [snoc_rank_castSucc]
      cases k' using Fin.lastCases with
      | last =>
        simp only [Fin.val_castSucc, Fin.val_last] at hk2
        have := p.isLt
        omega
      | cast k =>
        simp only [snoc, Fin.lastCases_castSucc]
        exact parent_interval T h2 (by simpa using hk1) (by simpa using hk2)

/-- Appending a max-rank position leaves `walkUp` of earlier positions unchanged. -/
lemma snoc_walkUp {poolSize : ℕ} (T : RankTuple Q poolSize) (s : Set Q)
    (r : Fin (poolSize + 1)) (hdisj : Disjoint s T.Qt)
    (hmax : ∀ i, (T.rank i).val < r.val) :
    ∀ (fuel : ℕ) (i : Fin T.arity),
      (T.snoc s r hdisj hmax).walkUp fuel (Fin.castSucc i) = T.walkUp fuel i := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    rw [RankTuple.walkUp_succ (T.snoc s r hdisj hmax) n (Fin.castSucc i),
      RankTuple.walkUp_succ T n i]
    congr 1
    · rw [snoc_rank_castSucc]
      rfl
    · rw [snoc_parent]
      cases h : T.parent i with
      | none => rfl
      | some p =>
        simp only [Option.map_some]
        by_cases hlt : (i : ℕ) < (p : ℕ)
        · rw [ite_eq_left hlt, ite_eq_left (by simpa using hlt)]
          exact ih p
        · rw [ite_eq_right hlt, ite_eq_right (by simpa using hlt)]

/-- Appending a max-rank position leaves `rankProfile` of earlier positions
    unchanged. -/
lemma snoc_rankProfile {poolSize : ℕ} (T : RankTuple Q poolSize) (s : Set Q)
    (r : Fin (poolSize + 1)) (hdisj : Disjoint s T.Qt)
    (hmax : ∀ i, (T.rank i).val < r.val) (i : Fin T.arity) :
    (T.snoc s r hdisj hmax).rankProfile (Fin.castSucc i) = T.rankProfile i := by
  unfold RankTuple.rankProfile
  change ((T.snoc s r hdisj hmax).walkUp (T.arity + 1) (Fin.castSucc i)).reverse
    = (T.walkUp T.arity i).reverse
  rw [snoc_walkUp]
  rw [← walkUp_stable_ge T (j := i) (d := T.arity) (by have := i.isLt; omega) 1]

end RankTuple

namespace MergeSpec

/-- Restrict a merge spec to a prefix of its pre-slice (the appended entry `e`
    lies beyond the prefix). -/
def restrictPrefix {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length) : MergeSpec ps K where
  ps_ne := hne
  grp := fun i => σ.grp (Fin.castLE (by simp) i)
  mono := by
    intro i j hij
    exact σ.mono (Fin.castLE (by simp) i) (Fin.castLE (by simp) j) (by simpa using hij)
  start0 := by
    have h := σ.start0
    simpa using h
  noSkip := by
    intro i h
    exact σ.noSkip (Fin.castLE (by simp) i) (by
      simp only [Fin.val_castLE]
      have hlen : (ps ++ [e]).length = ps.length + 1 := by simp
      omega)
  lt_k_single := by
    intro l hl i hi
    have hl' : ((ps ++ [e])[Fin.castLE (by simp) l]'(Fin.castLE (by simp) l).isLt).r < K := by
      simpa using hl
    have h := σ.lt_k_single (Fin.castLE (by simp) l) hl' (Fin.castLE (by simp) i)
      (by simpa using hi)
    simpa using h
  eq_k_right := by
    intro l hl i hli hgrp
    have hl' : ((ps ++ [e])[Fin.castLE (by simp) l]'(Fin.castLE (by simp) l).isLt).r = K := by
      simpa using hl
    have hli' : (Fin.castLE (by simp) l : Fin (ps ++ [e]).length) < Fin.castLE (by simp) i := by
      simpa using hli
    exact σ.eq_k_right (Fin.castLE (by simp) l) hl' (Fin.castLE (by simp) i) hli'
      (by simpa using hgrp)

end MergeSpec

/-- Union over `Fin (n+1)` splits into the `castSucc` prefix and the last. -/
lemma iUnion_fin_succ {α : Type*} {n : ℕ} {f : Fin (n + 1) → Set α} :
    (⋃ i, f i) = (⋃ i : Fin n, f (Fin.castSucc i)) ∪ f (Fin.last n) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.lastCases with
    | last => exact Or.inr hi
    | cast i => exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | hi)
    · exact ⟨Fin.castSucc i, hi⟩
    · exact ⟨Fin.last n, hi⟩

/-- **Merged entry of a prefix group** (strictly below the last position's group):
    the appended entry does not belong to it, so the merged entry is unchanged.
    `je` is the extended spec's group index with `je.val = j.val`; `hlt` places
    `j` below the last position's group label. -/
lemma mergedEntry_restrict {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (j : Fin ((σ.restrictPrefix hne).grpMax + 1)) (je : Fin (σ.grpMax + 1))
    (hjeval : (je : ℕ) = (j : ℕ))
    (hlt : (j : ℕ) < (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ)) :
    mergedEntry (ps ++ [e]) σ je = mergedEntry ps (σ.restrictPrefix hne) j := by
  have hlen : (ps ++ [e]).length = ps.length + 1 := by simp
  have hlast_ne : (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ) ≠ (je : ℕ) := by
    omega
  have hgrp : ∀ i : Fin ps.length,
      σ.grp (⟨(i : ℕ), by omega⟩ : Fin (ps ++ [e]).length)
        = (σ.restrictPrefix hne).grp i := fun i => rfl
  have hgetS : ∀ i : Fin ps.length,
      ((ps ++ [e])[(⟨(i : ℕ), by omega⟩ : Fin (ps ++ [e]).length)]).s = (ps[i]).s := by
    intro i
    exact congrArg PreEntry.s (List.getElem_append_left i.isLt)
  have hgetR : ∀ i : Fin ps.length,
      ((ps ++ [e])[(⟨(i : ℕ), by omega⟩ : Fin (ps ++ [e]).length)]).r = (ps[i]).r := by
    intro i
    exact congrArg PreEntry.r (List.getElem_append_left i.isLt)
  refine preEntry_ext ?_ ?_
  · simp only [mergedEntry]
    ext q
    simp only [Set.mem_iUnion, Set.mem_ite_empty_right]
    constructor
    · rintro ⟨i, hi, hq⟩
      by_cases hip : (i : ℕ) < ps.length
      · refine ⟨⟨(i : ℕ), hip⟩, ?_, ?_⟩
        · have hcast : (⟨((⟨(i : ℕ), hip⟩ : Fin ps.length) : ℕ), by omega⟩ :
              Fin (ps ++ [e]).length) = i := Fin.ext rfl
          rw [← hgrp, hcast, hi, hjeval]
        · rw [← hgetS]; exact hq
      · have hival : (i : ℕ) = ps.length := by have := i.isLt; omega
        have hieq : i = (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) := Fin.ext hival
        rw [hieq] at hi
        exact absurd hi hlast_ne
    · rintro ⟨i, hi, hq⟩
      refine ⟨(⟨(i : ℕ), by omega⟩ : Fin (ps ++ [e]).length), ?_, ?_⟩
      · rw [hgrp, hjeval]; exact hi
      · rw [hgetS]; exact hq
  · simp only [mergedEntry]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hx⟩
      by_cases hip : (i : ℕ) < ps.length
      · refine ⟨⟨(i : ℕ), hip⟩, ?_, ?_⟩
        · have hcast : (⟨((⟨(i : ℕ), hip⟩ : Fin ps.length) : ℕ), by omega⟩ :
              Fin (ps ++ [e]).length) = i := Fin.ext rfl
          rw [← hgrp, hcast, hi, hjeval]
        · rw [← hgetR]; exact hx
      · have hival : (i : ℕ) = ps.length := by have := i.isLt; omega
        have hieq : i = (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) := Fin.ext hival
        rw [hieq] at hi
        exact absurd hi hlast_ne
    · rintro ⟨i, hi, hx⟩
      refine ⟨(⟨(i : ℕ), by omega⟩ : Fin (ps ++ [e]).length), ?_, ?_⟩
      · rw [hgrp, hjeval]; exact hi
      · rw [hgetR]; exact hx

/-- **Merge slice decomposition:** if the appended entry forms the last, new group
    (`hsep`), then the merge of `ps ++ [e]` is the merge of `ps` followed by that
    last group's entry. -/
lemma mergeSlice_restrict {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (hsep : (σ.restrictPrefix hne).grpMax + 1
      = (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ)) :
    ∃ lastEntry : PreEntry Q,
      mergeSlice (ps ++ [e]) σ = mergeSlice ps (σ.restrictPrefix hne) ++ [lastEntry] ∧
      lastEntry = mergedEntry (ps ++ [e]) σ
        (⟨(σ.restrictPrefix hne).grpMax + 1, by
          have hgm : σ.grpMax
              = (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ) := by
            simp only [MergeSpec.grpMax]
            congr 1
            exact Fin.ext (by simp)
          omega⟩ : Fin (σ.grpMax + 1)) := by
  have hgm : σ.grpMax
      = (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ) := by
            simp only [MergeSpec.grpMax]
            congr 1
            exact Fin.ext (by simp)
  have hgrpMax : σ.grpMax = (σ.restrictPrefix hne).grpMax + 1 := by omega
  let lastEntry := mergedEntry (ps ++ [e]) σ
    (⟨(σ.restrictPrefix hne).grpMax + 1, by omega⟩ : Fin (σ.grpMax + 1))
  have hlen : (mergeSlice (ps ++ [e]) σ).length
      = (mergeSlice ps (σ.restrictPrefix hne) ++ [lastEntry]).length := by
    rw [mergeSlice_length, List.length_append, mergeSlice_length, List.length_singleton]
    omega
  refine ⟨lastEntry, ?_, rfl⟩
  apply List.ext_getElem
  · exact hlen
  · intro i hi1 hi2
    have hi1g : i < σ.grpMax + 1 := by simpa [mergeSlice_length] using hi1
    have hi2g : i < (σ.restrictPrefix hne).grpMax + 1 + 1 := by
      simpa [mergeSlice_length, List.length_append, List.length_singleton] using hi2
    by_cases hip : i < (σ.restrictPrefix hne).grpMax + 1
    · rw [mergeSlice_getElem σ ⟨i, hi1g⟩ hi1]
      rw [List.getElem_append_left (by rw [mergeSlice_length]; omega)]
      rw [mergeSlice_getElem (σ.restrictPrefix hne) ⟨i, hip⟩
        (by rw [mergeSlice_length]; exact hip)]
      exact mergedEntry_restrict σ hne ⟨i, hip⟩ ⟨i, hi1g⟩ rfl (by omega)
    · have hieq : i = (σ.restrictPrefix hne).grpMax + 1 := by omega
      rw [mergeSlice_getElem σ ⟨i, hi1g⟩ hi1]
      rw [List.getElem_append_right (by rw [mergeSlice_length]; omega)]
      have hz : i - List.length (mergeSlice ps (σ.restrictPrefix hne)) = 0 := by
        rw [mergeSlice_length]; omega
      rw [List.getElem_singleton (by omega)]
      change mergedEntry (ps ++ [e]) σ ⟨i, hi1g⟩ = lastEntry
      simp only [lastEntry]
      congr 1
      exact Fin.ext (by omega)

/-- **Singleton-group merged entry:** if `last` is the only position of its group,
    the merged entry of that group is `last` itself. -/
lemma mergedEntry_eq_of_single_group {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    (last : Fin ps.length) (j : Fin (σ.grpMax + 1))
    (hj : (j : ℕ) = σ.grp last)
    (hsingle : ∀ i : Fin ps.length, σ.grp i = σ.grp last → i = last) :
    mergedEntry ps σ j = ps[last] := by
  refine preEntry_ext ?_ ?_
  · simp only [mergedEntry]
    rw [hj]
    ext q
    simp only [Set.mem_iUnion, Set.mem_ite_empty_right]
    constructor
    · rintro ⟨i, hi, hq⟩
      rw [hsingle i hi] at hq
      exact hq
    · intro hq
      exact ⟨last, rfl, hq⟩
  · simp only [mergedEntry]
    rw [hj]
    have hset : {x | ∃ i : Fin ps.length, σ.grp i = σ.grp last ∧ (ps[i]'i.isLt).r = x}
        = {(ps[last]'last.isLt).r} := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp [hsingle i hi]
      · rintro rfl
        exact ⟨last, rfl, rfl⟩
    rw [hset, csInf_singleton]

/-- **The appended entry is its own (last) group:** under `hsep` the last group
    contains only the appended entry, so its merged entry is `e`. -/
lemma mergedEntry_last_eq_e {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (hsep : (σ.restrictPrefix hne).grpMax + 1
      = (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ))
    (j : Fin (σ.grpMax + 1))
    (hj : (j : ℕ) = (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ)) :
    mergedEntry (ps ++ [e]) σ j = e := by
  have hsingle : ∀ i : Fin (ps ++ [e]).length,
      σ.grp i = σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) →
        i = ⟨ps.length, by simp⟩ := by
    intro i hi
    have hlen : (ps ++ [e]).length = ps.length + 1 := by simp
    by_cases hip : (i : ℕ) < ps.length
    · exfalso
      have hle : σ.grp i ≤ (σ.restrictPrefix hne).grpMax := by
        have h : (σ.restrictPrefix hne).grp ⟨(i : ℕ), hip⟩ = σ.grp i := rfl
        rw [← h]
        exact (σ.restrictPrefix hne).grp_le_grpMax ⟨(i : ℕ), hip⟩
      omega
    · have hge : ps.length ≤ (i : ℕ) := Nat.le_of_not_lt hip
      have hlt : (i : ℕ) ≤ ps.length := by have := i.isLt; omega
      exact Fin.ext (Nat.le_antisymm hlt hge)
  have heq := mergedEntry_eq_of_single_group σ
    (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) j hj hsingle
  rw [heq]
  change (ps ++ [e])[ps.length]'(by simp) = e
  rw [List.getElem_append_right (Nat.le_refl ps.length)]
  simp

/-- **Merged ranks stay below `e.r`:** if every position of `ps` has rank `< e.r`,
    then so does every merged entry of `ps`. -/
lemma mergeSlice_ranks_lt_of_big {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {e : PreEntry Q} (hbig : ∀ e' ∈ ps, e'.r < e.r) :
    ∀ e' ∈ mergeSlice ps σ, e'.r < e.r := by
  intro e' he'
  rw [mergeSlice_eq, List.mem_ofFn] at he'
  obtain ⟨j, hj⟩ := he'
  obtain ⟨i, hi⟩ := σ.grp_surj (j : ℕ) (by have := j.isLt; omega)
  rw [← hj]
  exact lt_of_le_of_lt (mergedEntry_rank_le_of_grp' σ i j hi)
    (hbig (ps[i]) (List.getElem_mem i.isLt))

/-- **Normalized merge with an appended fresh-rank entry:** if the appended entry
    forms a new last group (`hsep`) and every prefix rank is below `e.r`, then the
    normalized merge is the prefix merge with `e` appended at a fresh last rank. -/
lemma normalize_mergeSlice_restrict {ps : PreSlice Q} {e : PreEntry Q} {K : ℕ}
    (σ : MergeSpec (ps ++ [e]) K) (hne : 0 < ps.length)
    (hsep : (σ.restrictPrefix hne).grpMax + 1
      = (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ))
    (hinj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (hbig : ∀ e' ∈ ps, e'.r < e.r) :
    normalize (mergeSlice (ps ++ [e]) σ)
      = normalize (mergeSlice ps (σ.restrictPrefix hne)) ++
          [⟨e.s, (mergeSlice ps (σ.restrictPrefix hne)).length⟩] := by
  have hgm : σ.grpMax
      = (σ.grp (⟨ps.length, by simp⟩ : Fin (ps ++ [e]).length) : ℕ) := by
    simp only [MergeSpec.grpMax]
    congr 1
    exact Fin.ext (by simp)
  obtain ⟨lastEntry, hmerge, hlastEntry⟩ := mergeSlice_restrict σ hne hsep
  have hlast : lastEntry = e := by
    rw [hlastEntry]
    exact mergedEntry_last_eq_e σ hne hsep _ hsep
  rw [hmerge, hlast]
  exact normalize_append_of_lt (mergeSlice ps (σ.restrictPrefix hne)) e
    (mergeSlice_ranks_nodup (σ.restrictPrefix hne) hinj)
    (mergeSlice_ranks_lt_of_big (σ.restrictPrefix hne) hbig)

/-- **`rankShift` of an appended maximum:** if every value of `l` is below `r`,
    appending `r` shifts `r` to `l.length` (the fresh last rank). -/
lemma rankShift_append_of_big {l : List ℕ} {r : ℕ} (hbig : ∀ x ∈ l, x < r) :
    rankShift (l ++ [r]) r = l.length := by
  unfold rankShift
  rw [List.filter_append]
  have hfil : l.filter (fun x => decide (x < r)) = l := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact decide_eq_true (hbig x hx)
  rw [hfil]
  simp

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

/-- The modular run's state after `n` steps from the modular initial state. -/
noncomputable abbrev mState (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) : MacroState Q σ :=
  mRun nba σs (ambientDec Q) (mInit nba σ) w n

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

/-- **Per-step terminal-regime bundle.**  Everything the two `profileLEk_finalComp`
    variants need from one run step, abstracted so it can be produced once and
    consumed per step (no giant duplicated signature).  Covers both the
    `Snew = ∅` (`profileLEk_finalComp`) and `Snew ≠ ∅` (`hstep_mono_general`)
    cases; the case itself is decided by `Set.eq_empty_or_nonempty`. -/
structure StepRegime (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) (n K : ℕ) where
  /-- the component is nonempty -/
  hpos : 0 < ((mState nba σ σs w n).comps i).arity
  /-- every set of the component is nonempty -/
  hne : ∀ j, (((mState nba σ σs w n).comps i).sets j).Nonempty
  /-- step entries avoid the relocate index set -/
  hsub : ∀ e ∈ ((mStep nba (mState nba σ σs w n) (w n)).comps i).toPreSlice,
    e.s ⊆ (Relocate.Wi σ (mStep nba (mState nba σ σs w n) (w n)).comps i)ᶜ
  /-- relabelled step ranks stay below the fresh rank -/
  hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponent hpos hne) (w n)).map
      (PreEntry.relabel (fun r => if (mState nba σ σs w n).poolSize ≤ r
        then r + (mState nba σ σs w n).offset i else r)),
      e.r < (mStep nba (mState nba σ σs w n) (w n)).poolSize + i
  /-- the pruned merged slice is nonempty -/
  hlen : 0 < (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).slice.length
  /-- the relabelled base slice is nonempty -/
  hprefix : 0 < (List.map (PreEntry.relabel (fun r => if (mState nba σ σs w n).poolSize ≤ r
      then r + (mState nba σ σs w n).offset i else r))
      (prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps i).toComponent
        hpos hne) (w n)) (dec := ambientDec Q)).slice).length
  /-- the base (pre-relabel) cut -/
  ks : ℕ
  /-- `ks` maps to the merged rank `mK` -/
  hκ : (fun r => if (mState nba σ σs w n).poolSize ≤ r
      then r + (mState nba σ σs w n).offset i else r) ks = mK nba (mState nba σ σs w n) (w n)
        (ambientDec Q)
  /-- the relabel is strictly monotone on base ranks -/
  hmono : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
      i).toComponent hpos hne) (w n))).slice).map (·.r),
    ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
      i).toComponent hpos hne) (w n))).slice).map (·.r), a < b →
      (fun r => if (mState nba σ σs w n).poolSize ≤ r then r + (mState nba σ σs w n).offset i
        else r) a < (fun r => if (mState nba σ σs w n).poolSize ≤ r
          then r + (mState nba σ σs w n).offset i else r) b
  /-- `localDenseRelabel` is strictly monotone on base ranks -/
  hρ : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
      i).toComponent hpos hne) (w n))).slice).map (·.r),
    ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
      i).toComponent hpos hne) (w n))).slice).map (·.r), a < b →
      localDenseRelabel (((mState nba σ σs w n).comps i).toComponent hpos hne) a
        < localDenseRelabel (((mState nba σ σs w n).comps i).toComponent hpos hne) b
  /-- the cut is at most the pruned slice's `domRank` -/
  hdom : K ≤ (prune (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponentLocal hpos hne) (w n))).domRank
  /-- the cut is at most the local arity -/
  hk_arity : K ≤ (((mState nba σ σs w n).comps i).toComponentLocal hpos hne).arity
  /-- the cut is dominated by the relabelled base cut -/
  hkt : K ≤ localDenseRelabel (((mState nba σ σs w n).comps i).toComponent hpos hne) ks
  /-- the pruned step slice is nonempty -/
  hne' : 0 < (prune (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponentLocal hpos hne) (w n))).slice.length

/-- **Per-step profile monotonicity from a `StepRegime`.**  Case-splits on
    `Snew = ∅` (`profileLEk_finalComp`) vs `Snew ≠ ∅` (`hstep_mono_general`).
    The conclusion is exactly the `hstep_mono` shape consumed by `hmono`. -/
lemma hstep_mono_of_regime (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n K : ℕ) (d : StepRegime nba σ σs w i n K) :
    ∀ p : Fin ((mState nba σ σs w n).comps i).arity,
      u (n + 1) ∈ MComponent.reducedSucc nba ((mState nba σ σs w n).comps i) p (w n) →
      profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (n + 1))
        (RankTuple.rankProfile ((mState nba σ σs w n).comps i).toRankTupleLocal p) := by
  intro p hp
  have hq2 : u (n + 1) ∈ ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs
      i).toRankTupleLocal).Qt := by
    rw [MComponent.toRankTupleLocal_Qt]
    have h := (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 (n + 1) i (hprt (n + 1))
    rwa [mRun_succ] at h
  obtain ⟨hquiet, hdensity⟩ :=
    hquiet_hdensity_of_domRank nba ((mState nba σ σs w n).comps i) d.hpos d.hne (w n) K
      d.hdom d.hk_arity
  rcases Set.eq_empty_or_nonempty
    (Relocate.Snew σ (mStep nba (mState nba σ σs w n) (w n)).comps
      (nba.setImage (mState nba σ σs w n).buffer (w n)) i) with hSnew | hneed
  · have hq_qt : u (n + 1) ∈ (hcomp nba
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) (w n)
        (settledSpecLocal nba (mState nba σ σs w n) (w n) σs i d.hpos d.hne d.hsub hSnew
          d.hbig d.hlen d.ks d.hκ d.hmono d.hρ)).Qt :=
      reducedSucc_subset_hcomp_Qt nba
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) (w n) _ p
        (reducedSucc_toComponentLocal nba ((mState nba σ σs w n).comps i) d.hpos d.hne p
          (w n) ▸ hp)
    have h := profileLEk_finalComp nba (mState nba σ σs w n) (w n) σs i d.hpos d.hne d.hsub
      hSnew d.hbig d.hlen d.ks d.hκ d.hmono d.hρ K d.hdom d.hkt hquiet hdensity d.hne'
      p (u (n + 1)) hp hq_qt hq2
    rw [← profileAt_succ_eq_finalComp nba σ σs (ambientDec Q) w u i hstart hrun hprt n] at h
    have hR : Soundness.rankProfile
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) p
        = RankTuple.rankProfile ((mState nba σ σs w n).comps i).toRankTupleLocal p :=
      Soundness.rankProfile_eq
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) p
    rw [hR] at h
    exact h
  · exact hstep_mono_general nba σ σs w u i hstart hrun hprt n d.hpos d.hne d.hsub hneed
      d.hbig d.hlen d.hprefix d.ks d.hκ d.hmono d.hρ K d.hdom d.hk_arity d.hkt d.hne' p hp

/-- **Modular `hmono` from per-step `StepRegime` data.**  Feeds
    `hstep_mono_of_regime` into `MacroState.hmono`: the run's rank-profile at any
    later time is `profileLEk K`-dominated by its profile at `N`. -/
theorem hmono_general (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (N K : ℕ)
    (hd : ∀ n, StepRegime nba σ σs w i n K) :
    ∀ m, profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (N + m))
      (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt N) := by
  refine MacroState.hmono nba σ σs (ambientDec Q) w u i hstart hrun hprt K N ?_
  intro n p hp
  exact hstep_mono_of_regime nba σ σs w u i hstart hrun hprt n K (hd n) p hp

/-- Every set of a run component is nonempty (the modular pipeline only keeps
    nonempty entries; for `n ≥ 1` this is `finalComp_sets_nonempty`). -/
lemma mState_comps_sets_nonempty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) (n : ℕ) (hn : 0 < n)
    (j : Fin ((mState nba σ σs w n).comps i).arity) :
    (((mState nba σ σs w n).comps i).sets j).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact finalComp_sets_nonempty nba (mState nba σ σs w m) (w m) (ambientDec Q) σs i j

/-- **`mStep`'s tracked set stays in `prt i`** when `prt i` is successor-closed
    (the terminal-regime "closed SCC" condition): the component tracks states in
    `prt i` (`tracked_subset`) and `step` takes successors. -/
lemma mStep_Qt_subset_prt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i) :
    ((mStep nba s x).comps i).Qt ⊆ σ.prt i := by
  rw [show ((mStep nba s x).comps i).Qt = nba.setImage ((s.comps i).Qt) x from
    MComponent.step_Qt nba (s.comps i) x (s.offset i) s.stepPool _]
  intro q' hq'
  rw [LTS.mem_setImage] at hq'
  obtain ⟨q, hq, htr⟩ := hq'
  exact hclosed q (s.tracked_subset i hq) x q' htr

/-- **`StepRegime.hsub` from the closed-SCC condition:** every stepped entry's set
    lies in `mStep`'s `Qt ⊆ prt i`, while `Wi = Qt \ prt i`. -/
lemma mStep_hsub_of_closed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i) :
    ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ := by
  have hQt_sub := mStep_Qt_subset_prt nba σ i s x hclosed
  intro e he q hq
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  have hq_Qt : q ∈ ((mStep nba s x).comps i).Qt := by
    rw [← toPreSlice_Qt ((mStep nba s x).comps i)]
    refine Set.mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
    rw [List.get_eq_getElem, hje]
    exact hq
  rw [Relocate.Wi, Set.mem_compl_iff, Set.mem_sdiff]
  exact fun h => h.2 (hQt_sub hq_Qt)

/-- **`StepRegime.hpos`:** a tracked run state (`hprt`) makes the component
    nonempty, hence its arity is positive. -/
lemma mState_comps_arity_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    0 < ((mState nba σ σs w n).comps i).arity :=
  MComponent.arity_pos_of_Qt_nonempty (c := (mState nba σ σs w n).comps i)
    ⟨u n, (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 n i (hprt n)⟩

/-- **`StepRegime.hne'`:** with totality, the pruned step slice of the local view
    is nonempty. -/
lemma stepRegime_hne' (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    0 < (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponentLocal hpos hne) x)
      (dec := ambientDec Q)).slice.length :=
  LeanNbadet.Determinize.Exec.prune_step_slice_nonempty nba htotal _ x (ambientDec Q)

/-- **`StepRegime.hprefix`:** the same for the relabelled global view (length is
    preserved by `List.map`). -/
lemma stepRegime_hprefix (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    0 < (List.map (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice).length := by
  rw [List.length_map]
  exact LeanNbadet.Determinize.Exec.prune_step_slice_nonempty nba htotal _ x (ambientDec Q)

/-- **`StepRegime.hlen`:** the pruned merged slice is nonempty, else `finalComp`
    would have arity `0` (`mergedSlices` falls back to `[]`) and could not track
    the run's successor. -/
lemma stepRegime_hlen (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    0 < (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).slice.length := by
  have hq2 : u (n + 1) ∈
      ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs
        i).toRankTupleLocal).Qt := by
    rw [MComponent.toRankTupleLocal_Qt]
    have h := (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 (n + 1) i (hprt (n + 1))
    rwa [mRun_succ] at h
  by_contra h
  rw [MComponent.toRankTupleLocal_Qt, MComponent.mem_Qt] at hq2
  obtain ⟨j, _⟩ := hq2
  have har : (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity = 0 := by
    simp [finalComp, mergedSlices, h]
  rw [har] at j
  exact Fin.elim0 j

/-- **`StepRegime.hbig`:** every relabelled base-step rank is below Snew's fresh
    rank `stepPool + i`.  Base step ranks are `< poolSize + arity`
    (`step_ranks_lt`); `φ` adds `offset i` only to ranks `≥ poolSize`, and
    `offset i + arity ≤ totalArity`, so they stay `≤ poolSize + totalArity`. -/
lemma stepRegime_hbig (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty) :
    ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
      e.r < (mStep nba s x).poolSize + i := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  rw [PreEntry.relabel_r]
  have hlt : e.r < s.poolSize + (s.comps i).arity :=
    step_ranks_lt nba ((s.comps i).toComponent hpos hne) x e he
  have hoff := s.offset_add_arity_le_total i
  change (if s.poolSize ≤ e.r then e.r + s.offset i else e.r) < s.poolSize + s.totalArity + i
  split_ifs with h
  · omega
  · omega

/-- **`StepRegime` constructor (for `n ≥ 1`).**  All structural fields are
    discharged from the closed-SCC condition + totality; the cut-design fields
    (`ks`, `hκ`, `hmono`, `hρ`, `hdom`, `hk_arity`, `hkt`) are supplied by the
    terminal-regime event argument, exactly as the base takes `k` and
    `hdomrank_ge_k` as hypotheses. -/
noncomputable def stepRegimeOf (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n K : ℕ) (hn : 0 < n)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (ks : ℕ)
    (hκ : (fun r => if (mState nba σ σs w n).poolSize ≤ r
        then r + (mState nba σ σs w n).offset i else r) ks
        = mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hmono : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
        a < b → (fun r => if (mState nba σ σs w n).poolSize ≤ r
          then r + (mState nba σ σs w n).offset i else r) a
          < (fun r => if (mState nba σ σs w n).poolSize ≤ r
            then r + (mState nba σ σs w n).offset i else r) b)
    (hρ : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
        a < b → localDenseRelabel (((mState nba σ σs w n).comps i).toComponent
          (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) a
          < localDenseRelabel (((mState nba σ σs w n).comps i).toComponent
          (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) b)
    (hdom : K ≤ (prune (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponentLocal
        (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
        (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).domRank)
    (hk_arity : K ≤ (((mState nba σ σs w n).comps i).toComponentLocal
        (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
        (mState_comps_sets_nonempty nba σ σs w i n hn)).arity)
    (hkt : K ≤ localDenseRelabel (((mState nba σ σs w n).comps i).toComponent
        (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
        (mState_comps_sets_nonempty nba σ σs w i n hn)) ks) :
    StepRegime nba σ σs w i n K :=
  { hpos := mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n
    hne := fun j => mState_comps_sets_nonempty nba σ σs w i n hn j
    hsub := mStep_hsub_of_closed nba σ i (mState nba σ σs w n) (w n) hclosed
    hbig := stepRegime_hbig nba σ i (mState nba σ σs w n) (w n)
      (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
      (fun j => mState_comps_sets_nonempty nba σ σs w i n hn j)
    hlen := stepRegime_hlen nba σ σs w u i hstart hrun hprt n
    hprefix := stepRegime_hprefix nba σ i (mState nba σ σs w n) (w n)
      (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
      (fun j => mState_comps_sets_nonempty nba σ σs w i n hn j) htotal
    ks := ks
    hκ := hκ
    hmono := hmono
    hρ := hρ
    hdom := hdom
    hk_arity := hk_arity
    hkt := hkt
    hne' := stepRegime_hne' nba σ i (mState nba σ σs w n) (w n)
      (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
      (fun j => mState_comps_sets_nonempty nba σ σs w i n hn j) htotal }

/-- **Modular `hmono` from `N`.**  Like `MacroState.hmono`, but the per-step
    monotonicity is only required for `n ≥ N` (so `StepRegime`-style data valid
    from the settling time `N` suffices). -/
theorem hmono_from (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (N K : ℕ)
    (hstep : ∀ n, N ≤ n → ∀ p : Fin ((mState nba σ σs w n).comps i).arity,
        u (n + 1) ∈ MComponent.reducedSucc nba ((mState nba σ σs w n).comps i) p (w n) →
        profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (n + 1))
          (RankTuple.rankProfile ((mState nba σ σs w n).comps i).toRankTupleLocal p)) :
    ∀ m, profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (N + m))
      (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt N) := by
  intro m
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    exact profileLEk_trans K
      (MacroState.hmono_step nba σ σs (ambientDec Q) w u i hstart hrun hprt K (N + m)
        (hstep (N + m) (by omega))) ih

/-- **`StepRegime.hmono` + `hρ` from `ks` being a step rank.**  `ks` is the
    `φ`-preimage of the global dominating rank `mK`, which is a rank of a pruned
    step entry, hence a step rank.  Then `step_rank_relabel_lt` and
    `localDenseRelabel_lt_of_mem_step` give strict monotonicity on
    `ks :: pruned-step-ranks`. -/
lemma hmono_hρ_of_mem_step (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    {ks : ℕ}
    (hk : ks ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map (·.r)) :
    (∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice).map (·.r), a < b →
        (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
          < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b) ∧
    (∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice).map (·.r), a < b →
        localDenseRelabel ((s.comps i).toComponent hpos hne) a
          < localDenseRelabel ((s.comps i).toComponent hpos hne) b) := by
  constructor
  · intro a ha b hb hab
    refine MComponent.step_rank_relabel_lt nba ((s.comps i).toComponent hpos hne) x
      (s.offset i) ?_ ?_ hab
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hk
      · exact prune_slice_ranks_subset _ a ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hk
      · exact prune_slice_ranks_subset _ b hb'
  · exact localDenseRelabel_lt_of_mem_step nba ((s.comps i).toComponent hpos hne) x hk

/-- **`mK` is the minimum event** when the event set is nonempty (so it is a
    green or red rank of some tuple's prune). -/
lemma mK_mem_mEvents (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : (mEvents nba s x dec).Nonempty) :
    mK nba s x dec ∈ mEvents nba s x dec := by
  unfold mK
  rw [dite_eq_left h]
  exact Nat.sInf_mem h

/-- **Green step of `TailSound`:** if the minimum event `mK` equals `k` and `k`
    is not red, then `k` is green (the event set is nonempty).  Generalizes the
    `hgen` step of `tailSound_single`. -/
lemma mem_mGreen_of_mK_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {k : ℕ} (hmk : mK nba s x dec = k) (hred : k ∉ mRed nba s x dec)
    (hev : (mEvents nba s x dec).Nonempty) :
    k ∈ mGreen nba s x dec := by
  have hmem : k ∈ mEvents nba s x dec := by
    rw [← hmk]; exact mK_mem_mEvents nba σ s x dec hev
  rw [mEvents, Set.mem_union] at hmem
  rcases hmem with hg | hr
  · exact hg
  · exact absurd hr hred


/-- **`profileAt` is bounded:** its `k`-cut has length `≤ k+1` and all its ranks
    are `< (mRun … n).poolSize ≤ max σ.m |Q|`.  Mirrors `profileAt_hboundedσ`. -/
lemma profileAt_hbounded (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k : ℕ) :
    ∃ bound : ℕ, ∀ n,
      (kcut k (profileAt nba σ σs dec w u i hstart hrun hprt n)).length ≤ bound ∧
      ∀ r ∈ kcut k (profileAt nba σ σs dec w u i hstart hrun hprt n), r ≤ bound + k := by
  refine ⟨max (k + 1) (max σ.m (Fintype.card Q)), ?_⟩
  intro n
  obtain ⟨pos, _hidx, hprof⟩ := profileAt_eq_rankProfile nba σ σs dec w u i hstart hrun hprt n
  have hpool : (mRun nba σs dec (mInit nba σ) w n).poolSize ≤ max σ.m (Fintype.card Q) := by
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0
      change (mInit nba σ).poolSize ≤ max σ.m (Fintype.card Q)
      rw [show (mInit nba σ).poolSize = σ.m from rfl]
      exact Nat.le_max_left _ _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [mRun_succ]
      exact (mTransition_poolSize_le_card nba (mRun nba σs dec (mInit nba σ) w m)
        (w m) dec σs).trans (Nat.le_max_right σ.m (Fintype.card Q))
  constructor
  · rw [hprof]
    exact (kcut_length_le_of_pairwise_lt (RankTuple.rankProfile_strictly_increasing
      ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTupleLocal pos)).trans
      (Nat.le_max_left _ _)
  · intro r hr
    rw [hprof] at hr
    have hlt := RankTuple.rankProfile_elements_lt_poolSize
      ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTupleLocal pos r
      (kcut_elements_mem r hr)
    have hle : max σ.m (Fintype.card Q) ≤ max (k + 1) (max σ.m (Fintype.card Q)) :=
      Nat.le_max_right _ _
    omega


/-- **`profileAt` stabilizes:** given per-step `profileLEk k` monotonicity from
    `M`, the modular profile's `k`-cut is eventually constant (generic
    `profile_stabilizes` + `profileAt_hbounded`). -/
lemma profileAt_stabilizes (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hstep : ∀ n, M ≤ n →
      profileLEk k (profileAt nba σ σs dec w u i hstart hrun hprt (n + 1))
        (profileAt nba σ σs dec w u i hstart hrun hprt n)) :
    ∃ i₀, ∀ n ≥ i₀,
      profileEqk k (profileAt nba σ σs dec w u i hstart hrun hprt n)
        (profileAt nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
  obtain ⟨bound, hbounded⟩ := profileAt_hbounded nba σ σs dec w u i hstart hrun hprt k
  obtain ⟨i₀', hstab⟩ := profile_stabilizes
    (fun t => profileAt nba σ σs dec w u i hstart hrun hprt (M + t)) k bound
    (fun t => hstep (M + t) (by omega)) (fun t => hbounded (M + t))
  refine ⟨M + i₀', fun n hn => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = M + t := ⟨n - M, by omega⟩
  exact hstab t (by omega)


/-- **Global-dense modular `profileAt`.**  Unlike `profileAt` (which uses
    `toRankTupleLocal`, ranks compressed to `0..arity-1`), this uses
    `MComponent.toRankTuple` — the ranks are the **global-dense**
    `finalComp.rank = rankShift (allRanks …)`, a total order over all tuples.
    This is the scale in which the thesis's Step 3/4 red-killing works: a red
    rank `k` in *any* tuple shifts the run's ranks. -/
noncomputable def profileAtGlobal (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) : List ℕ :=
  RankTuple.rankProfileOf ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple (u n)
    ((mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n))

/-- `profileAtGlobal n` is the global-dense rank-profile at `u n`'s position. -/
lemma profileAtGlobal_eq_rankProfile (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ pos : Fin (((mRun nba σs dec (mInit nba σ) w n).comps i)).arity,
      ((mRun nba σs dec (mInit nba σ) w n).comps i).idxOf (u n) = some pos ∧
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt n
        = RankTuple.rankProfile ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple pos := by
  let c := (mRun nba σs dec (mInit nba σ) w n).comps i
  have hmem : u n ∈ c.Qt := (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  rw [MComponent.mem_Qt] at hmem
  obtain ⟨pos, hpos⟩ := hmem
  refine ⟨pos, ?_, ?_⟩
  · exact RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hpos
  · unfold profileAtGlobal
    exact RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u n) _ pos hpos


/-- **Global-dense `profileAtGlobal` is bounded** (same bound as `profileAt`): the
    global ranks are `< (mRun … n).poolSize ≤ max σ.m |Q|`. -/
lemma profileAtGlobal_hbounded (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k : ℕ) :
    ∃ bound : ℕ, ∀ n,
      (kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)).length ≤ bound ∧
      ∀ r ∈ kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n), r ≤ bound + k := by
  refine ⟨max (k + 1) (max σ.m (Fintype.card Q)), ?_⟩
  intro n
  obtain ⟨pos, _hidx, hprof⟩ := profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt n
  have hpool : (mRun nba σs dec (mInit nba σ) w n).poolSize ≤ max σ.m (Fintype.card Q) := by
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0
      change (mInit nba σ).poolSize ≤ max σ.m (Fintype.card Q)
      rw [show (mInit nba σ).poolSize = σ.m from rfl]
      exact Nat.le_max_left _ _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [mRun_succ]
      exact (mTransition_poolSize_le_card nba (mRun nba σs dec (mInit nba σ) w m)
        (w m) dec σs).trans (Nat.le_max_right σ.m (Fintype.card Q))
  constructor
  · rw [hprof]
    exact (kcut_length_le_of_pairwise_lt (RankTuple.rankProfile_strictly_increasing
      ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple pos)).trans
      (Nat.le_max_left _ _)
  · intro r hr
    rw [hprof] at hr
    have hlt := RankTuple.rankProfile_elements_lt_poolSize
      ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple pos r
      (kcut_elements_mem r hr)
    have hle : max σ.m (Fintype.card Q) ≤ max (k + 1) (max σ.m (Fintype.card Q)) :=
      Nat.le_max_right _ _
    omega

end LeanNbadet.Determinize
