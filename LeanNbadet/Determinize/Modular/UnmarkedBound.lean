/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.GoodPred
public import LeanNbadet.Prelim.Konig

/-! # The uniform unmarked bound (König) for the modular run-DAG -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- Run state at (absolute) level `n` for a generic `dec`. -/
noncomputable abbrev mS [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (n : ℕ) : MacroState Q σ :=
  mRun nba σs dec (mInit nba σ) w n

/-- Modular run-DAG prefix reachability, indexed by level *offset* `s` from
`t0` (so `step` uses `t0+(s+1)`, definitionally `(t0+s)+1`). -/
inductive MReach [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t0 j₀ : ℕ) (i : Fin σ.m)
    (P : (s : ℕ) → Fin ((mS nba σ σs dec w (t0 + s)).comps i).arity → Prop) :
    ℕ → ℕ → Prop
  | zero (hb : j₀ < ((mS nba σ σs dec w (t0 + 0)).comps i).arity) (hr : P 0 ⟨j₀, hb⟩) :
      MReach nba σ σs dec w t0 j₀ i P 0 j₀
  | step {s j j'} (h : MReach nba σ σs dec w t0 j₀ i P s j)
      (hb : j < ((mS nba σ σs dec w (t0 + s)).comps i).arity) (hr : P s ⟨j, hb⟩)
      (hb' : j' < ((mS nba σ σs dec w (t0 + (s + 1))).comps i).arity)
      (hr' : P (s + 1) ⟨j', hb'⟩)
      (hedge : mDagEdgeXN nba σ σs dec (mS nba σ σs dec w (t0 + s)) (w (t0 + s))
        i j hb i j' hb')
      (hnm : ¬ mDagMarkedXN nba σ σs dec (mS nba σ σs dec w (t0 + s)) (w (t0 + s))
        i j hb i j' hb') :
      MReach nba σ σs dec w t0 j₀ i P (s + 1) j'

/-- Unmarked reachability (`P` trivial): a path where no DAG edge is marked. -/
abbrev mUReach [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t0 j₀ : ℕ) (i : Fin σ.m) : ℕ → ℕ → Prop :=
  MReach nba σ σs dec w t0 j₀ i (fun _ _ => True)

lemma mUReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin σ.m}
    (h : mUReach nba σ σs dec w t0 j₀ i s j) :
    j < ((mS nba σ σs dec w (t0 + s)).comps i).arity := by
  induction h with
  | zero hb _ => exact hb
  | step _ _ _ hb' _ _ _ => exact hb'

lemma mUReach.start [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin σ.m}
    (h : mUReach nba σ σs dec w t0 j₀ i s j) (h0 : s = 0) : j = j₀ := by
  subst h0; cases h with | zero => rfl

/-- A modular unmarked edge from level `L` to `L+1`. -/
def mBadRel [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t0 s : ℕ) (i : Fin σ.m) (j j' : ℕ) : Prop :=
  ∃ (hb : j < ((mS nba σ σs dec w (t0 + s)).comps i).arity)
    (hb' : j' < ((mS nba σ σs dec w (t0 + (s + 1))).comps i).arity),
    mDagEdgeXN nba σ σs dec (mS nba σ σs dec w (t0 + s)) (w (t0 + s)) i j hb i j' hb'
    ∧ ¬ mDagMarkedXN nba σ σs dec (mS nba σ σs dec w (t0 + s)) (w (t0 + s))
        i j hb i j' hb'

/-- **The uniform unmarked bound** (thesis det:1888–1898): for any level `t`,
there is a length `S` such that no unmarked run-DAG path of length `S` starts
in `mGoodSet(t)`. -/
theorem mUnmarkedLengthBound [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {t0 t k : ℕ} (ht0 : 0 < t) (ht : t0 ≤ t)
    (i : Fin σ.m) (hreg : mRunStabilization nba σ σs w k t0 i)
    (hk_t : ∃ p : Fin ((runMacroState nba σ σs w t).comps i).arity,
      (((runMacroState nba σ σs w t).comps i).rank p).val = k) :
    ∃ S, ∀ (p : ℕ → ℕ),
      p 0 ≤ (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t : ℕ) →
      (∀ l, goodLeftBoundary nba σ σs (ambientDec Q) w t i k hk_t = some l → l < p 0) →
      ¬ mUnmarkedRun nba σ σs (ambientDec Q) w t S i p := by
  classical
  by_contra hcon
  push Not at hcon
  set S : ℕ → Set ℕ := fun s => {j | ∃ j₀ : ℕ,
    j₀ ≤ (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t : ℕ) ∧
    (∀ l, goodLeftBoundary nba σ σs (ambientDec Q) w t i k hk_t = some l → l < j₀) ∧
    mUReach nba σ σs (ambientDec Q) w t j₀ i s j} with hSdef
  have hS : ∀ s, (S s).Nonempty := by
    intro s
    obtain ⟨p, hp0r, hp0l, hunm⟩ := hcon s
    obtain ⟨hp, heds, hnms⟩ := hunm
    have hbuild : ∀ s' ≤ s, mUReach nba σ σs (ambientDec Q) w t (p 0) i s' (p s') := by
      intro s'
      induction s' with
      | zero => intro _; exact MReach.zero (hp 0 (by omega)) trivial
      | succ s' ih =>
        intro hs'
        exact MReach.step (ih (by omega)) (hp s' (by omega)) trivial
          (hp (s' + 1) (by omega)) trivial (heds s' (by omega)) (hnms s' (by omega))
    exact ⟨p s, p 0, hp0r, hp0l, hbuild s le_rfl⟩
  have hSfin : ∀ s, (S s).Finite := by
    intro s
    refine Set.Finite.subset (Finset.finite_toSet
      (Finset.range (((mS nba σ σs (ambientDec Q) w (t + s)).comps i).arity + 1))) ?_
    rintro j ⟨j₀, -, -, h⟩
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_of_lt (mUReach.bound nba σ σs (ambientDec Q) w h))
  have hR : ∀ s j', j' ∈ S (s + 1) → ∃ j ∈ S s,
      mBadRel nba σ σs (ambientDec Q) w t s i j j' := by
    rintro s j' ⟨j₀, hj₀r, hj₀l, hreach⟩
    cases hreach with
    | step h hb hr hb' hr' hedge hnm =>
      exact ⟨_, ⟨j₀, hj₀r, hj₀l, h⟩, hb, hb', hedge, hnm⟩
  obtain ⟨f, hfS, hfR⟩ :=
    konig_finite S (fun s j j' => mBadRel nba σ σs (ambientDec Q) w t s i j j')
      hS hSfin hR
  obtain ⟨j₀, hj₀r, hj₀l, h0reach⟩ := hfS 0
  have hf0 : f 0 = j₀ := mUReach.start nba σ σs (ambientDec Q) w h0reach rfl
  have hbad : mBadFromSameN nba σ σs (ambientDec Q) w t i (f 0) := by
    refine ⟨(fun r => mS nba σ σs (ambientDec Q) w (t + r)),
          (fun r => w (t + r)), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl),
          f, ?_, rfl, ?_, ?_⟩
    · intro r
      obtain ⟨_, _, _, hreach⟩ := hfS r
      exact mUReach.bound nba σ σs (ambientDec Q) w hreach
    · intro r
      exact (hfR r).choose_spec.choose_spec.1
    · intro r
      exact (hfR r).choose_spec.choose_spec.2
  rcases lt_trichotomy (f 0) ((mRankIdx nba σ σs (ambientDec Q) w t i k hk_t : Fin _) : ℕ) with
    hlt | heq | hgt
  · have hmem : f 0 ∈ goodLeftBoundaryCandidates nba σ σs (ambientDec Q) w t i k hk_t := by
      rw [goodLeftBoundaryCandidates, Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_trans hlt (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t).isLt, ?_⟩
      rw [ite_eq_left hlt]
      exact hbad
    obtain ⟨l, hl⟩ : ∃ l, goodLeftBoundary nba σ σs (ambientDec Q) w t i k hk_t = some l := by
      cases hgl : goodLeftBoundary nba σ σs (ambientDec Q) w t i k hk_t with
      | none =>
        rw [goodLeftBoundary_none_iff nba σ σs (ambientDec Q) w t i k hk_t] at hgl
        exact absurd hmem (by rw [hgl]; simp)
      | some l => exact ⟨l, rfl⟩
    have hle := goodLeftBoundary_mem_bounds nba σ σs (ambientDec Q) w t i k hk_t hl hmem
    rw [hf0] at hle
    exact absurd hle (not_le.mpr (hj₀l l hl))
  · rw [heq] at hbad
    have hregNot : ∀ n ≥ t, k ≤ dominantRank nba (runMacroState nba σ σs w n) (w n) (ambientDec Q)
        ∧ k ≤ (runMacroState nba σ σs w n).poolSize
        ∧ (∀ v < k, v ∉ mEvents nba (runMacroState nba σ σs w n) (w n) (ambientDec Q))
        ∧ rankShift (allRanks nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) σs) k = k := by
      intro n hn
      obtain ⟨a, b, c, _, d, _, _⟩ := hreg.1 n (le_trans ht hn)
      exact ⟨a, b, c, d⟩
    exact not_mBadFromSameN_of_rank_eq_k nba σ σs w ht0 i hregNot hreg.2
      ((mRankIdx nba σ σs (ambientDec Q) w t i k hk_t : Fin _) : ℕ)
      (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t).isLt
      (mRankIdx_spec nba σ σs (ambientDec Q) w t i k hk_t) hbad
  · rw [hf0] at hgt
    exact absurd hj₀r (not_le.mpr hgt)

end LeanNbadet.Determinize
