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

Leaf module for the `hstep_mono` assembly brick: it composes the base pipeline's
`step_profile_mono_spec` with the full successor correspondence
(`hcomp_toComponentLocal_profile`) to bound the modular successor tuple's
rank-profile by the predecessor position's local-dense profile.

The final composition uses the `Soundness`/`RankTuple` profile-API bridges from
`Modular/ProfileMono.lean`, and the forms are chosen so the dependent defeq
checks stay cheap (default heartbeat limit).  It is a **leaf** (imported only by
the `Modular` barrel), so it is checked once and then cached; editing it does not
rebuild any other module.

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
    K hdom hkt p q hmem' hq_qt hquiet hdensity hne'
  have hsp' : profileLEk K
      (((hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocal nba s x σs i hpos hne hsub hSnew hbig hlen ks hκ hmono hρ)
        ).toRankTuple).rankProfileOf q hq_qt)
      (rankProfile ((s.comps i).toComponentLocal hpos hne) p) := by
    simpa only [rankProfileOf_eq_rankTuple] using hsp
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

end LeanNbadet.Determinize
