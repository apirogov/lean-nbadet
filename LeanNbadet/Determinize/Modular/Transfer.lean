/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Correctness
public import LeanNbadet.Determinize.Modular.Regime
public import LeanNbadet.Determinize.Modular.UnmarkedBound
public import LeanNbadet.Determinize.Modular.GoodSet
public import LeanNbadet.Determinize.Modular.GoodPred

/-!
# The final completeness transfer (`TailComplete → accepting run`)

Mirrors `E3.goodpieces` on the modular `mGoodSet`/`mGoodReach`/`mUnmarkedLengthBound`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- **Good-pieces reachability** (modular): there is a length `S > 0` such that
every state of `mGoodSet` at time `t+S` is reachable by an accepting length-`S`
run segment from some state of `mGoodSet` at time `t`. -/
theorem mGoodpieces [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {k t0 : ℕ} (i : Fin σ.m)
    (hreg : mRegime nba σ σs w k t0 i) {t : ℕ} (ht0 : 0 < t) (ht : t0 ≤ t)
    (hk_t : ∃ p : Fin ((mState nba σ σs w t).comps i).arity,
      (((mState nba σ σs w t).comps i).rank p).val = k) :
    ∃ S, 0 < S ∧
      ∀ q ∈ mGoodSet nba σ σs (ambientDec Q) w (t + S) i k
          ((hreg.1 (t + S) (by omega)).2.2.2.2.2.1),
        ∃ (p : Q), p ∈ mGoodSet nba σ σs (ambientDec Q) w t i k hk_t ∧
          ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
            (∀ r < S, nba.Tr (qs r) (w (t + r)) (qs (r + 1))) ∧
            ∃ r < S, qs (r + 1) ∈ nba.accept := by
  obtain ⟨S, hS⟩ := mUnmarkedLengthBound nba σ σs w ht0 ht i hreg hk_t
  have hSpos : 0 < S := by
    by_contra hcon
    push Not at hcon
    have hzero : S = 0 := by omega
    subst hzero
    refine hS (fun _ => ((mRankIdx nba σ σs (ambientDec Q) w t i k hk_t : Fin _) : ℕ))
      le_rfl (fun l hl => mGoodLeft_lt nba σ σs (ambientDec Q) w t i k hk_t hl) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have : r = 0 := by omega
      subst this
      simpa only [Nat.add_zero] using (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t).isLt
    · intro r hr; omega
    · intro r hr; omega
  exact ⟨S, hSpos, fun q hq => mGoodReach nba σ σs w i hreg ht hk_t hS hq⟩

/-- **Every state of the modular macro-state at time `t` is reachable from a
start state** by an NBA run segment over the first `t` letters (reverse
induction through `mem_reducedSucc_of_mem_finalComp`, using `SCCPreserving` for
an empty buffer). -/
lemma mReachFromStart [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hSCC : SCCPreserving nba σ) (t : ℕ)
    {q : Q} {i : Fin σ.m} {j : Fin ((mState nba σ σs w t).comps i).arity}
    (hq : q ∈ ((mState nba σ σs w t).comps i).sets j) :
    ∃ p ∈ nba.start, ∃ qs : ℕ → Q, qs 0 = p ∧ qs t = q ∧
      ∀ r < t, nba.Tr (qs r) (w r) (qs (r + 1)) := by
  classical
  let G : ℕ → Set Q := fun r => {q | ∃ (i : Fin σ.m)
    (j : Fin ((mState nba σ σs w r).comps i).arity),
      q ∈ ((mState nba σ σs w r).comps i).sets j}
  let RR : ℕ → Q → Q → Prop := fun r p q' => nba.Tr p (w r) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    obtain ⟨i2, j2, hj2⟩ := hq'
    have hbuf : (mState nba σ σs w r).buffer = ∅ := buffer_eq_empty_of_scc nba σ hSCC _
    obtain ⟨i1, p, hred⟩ := mem_reducedSucc_of_mem_finalComp nba σ σs (ambientDec Q)
      (mState nba σ σs w r) (w r) hbuf i2 j2
      (by simpa only [mState, mRun_succ, mTransition] using hj2)
    have himg : q' ∈ nba.setImage (((mState nba σ σs w r).comps i1).sets p) (w r) := by
      have h := hred
      rw [MComponent.reducedSucc] at h
      exact h.1
    rw [LTS.mem_setImage] at himg
    obtain ⟨s, hs, htr⟩ := himg
    exact ⟨s, ⟨i1, p, hs⟩, htr⟩
  obtain ⟨pf, hpf0, hpft, hpfIP⟩ :=
    ancestor G RR hR t q ⟨i, j, hq⟩ 0 (by omega)
  refine ⟨pf 0, ?_, pf, rfl, hpft, ?_⟩
  · obtain ⟨i0, j0, hj0⟩ := hpf0
    exact Set.inter_subset_left (by simpa only [mState, mRun_zero, mInit] using hj0)
  · intro r hr
    simpa only [Nat.zero_add] using hpfIP.step r (by omega) hr

end LeanNbadet.Determinize
