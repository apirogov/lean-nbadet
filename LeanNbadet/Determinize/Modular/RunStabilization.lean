/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.DirectProof
public import LeanNbadet.Determinize.Modular.GoodPred
public import LeanNbadet.Determinize.Modular.RightNoEntry
public import LeanNbadet.Determinize.Modular.RunDag
public import LeanNbadet.Determinize.Modular.Scc

/-!
# From `CompletenessCondition` to good-pieces run stabilization (`mRunStabilization`)
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- **The good-pieces run-stabilization condition from `CompletenessCondition`.** -/
theorem mRunStabilization_of_CompletenessCondition [Fintype Q] (nba : NA.Buchi Q Symbol) (σ :
    ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) (j r : ℕ)
    (hT : CompletenessCondition nba σ (ambientDec Q) σs w i j r) :
    ∃ t0, mRunStabilization nba σ σs w r t0 i := by
  classical
  have hprio_ge : ∀ᶠ n in atTop,
      2 * r + 2 ≤ mPrio nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) :=
    eventually_two_mul_add_two_le_of_forall_lt_not_frequently
      (fun n => mPrio nba (runMacroState nba σ σs w n) (w n) (ambientDec Q)) hT.2.2.2.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hprio_ge.and hT.2.2.1)
  obtain ⟨n0, hn0_green, hn0_ge⟩ :=
    (hT.2.2.2.1.and_eventually (Filter.eventually_atTop.2 ⟨max N 1, fun n hn => hn⟩)).exists
  have hn0N : N ≤ n0 := le_trans (le_max_left N 1) hn0_ge
  have hn0_1 : 1 ≤ n0 := le_trans (le_max_right N 1) hn0_ge
  have hex_base : ∃ p : Fin ((runMacroState nba σ σs w (n0 + 1)).comps i).arity,
      (((runMacroState nba σ σs w (n0 + 1)).comps i).rank p).val = r := by
    let s := runMacroState nba σ σs w n0
    let x := w n0
    have hk_le : r ≤ dominantRank nba s x (ambientDec Q) :=
      le_dominantRank_of_mPrio_ge nba s x (ambientDec Q) (hN n0 hn0N).1
    have hno : ∀ v < r, v ∉ mEvents nba s x (ambientDec Q) := by
      intro v hv hmem
      exact absurd (dominantRank_le_of_mem_events nba s x (ambientDec Q) hmem) (by omega)
    have hrB : r < s.stepPool + σ.m :=
      mEvents_lt nba s x (ambientDec Q) (by
        rw [mEvents, Set.mem_union]
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, by simpa only [s, x] using hn0_green⟩))
    have hfrozen := rankShift_allRanks_eq_of_no_events nba σ σs w (n := n0) hn0_1
      (by simpa only [s, x] using hrB) (by simpa only [s, x] using hk_le) hno
    obtain ⟨e, he_mem, he_r, -⟩ :=
      exists_slice_entry_of_green nba s x (ambientDec Q) i (by simpa only [s, x] using hn0_green)
    obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he_mem
    let slF : Fin (pruneTuple nba s x (ambientDec Q) i).slice.length := ⟨sl, hsl_idx⟩
    have hm : 0 < (pruneTuple nba s x (ambientDec Q) i).slice.length :=
      List.length_pos_iff_exists_mem.mpr ⟨e, he_mem⟩
    have hsl_r : ((pruneTuple nba s x (ambientDec Q) i).slice.get slF).r = r := by
      change ((pruneTuple nba s x (ambientDec Q) i).slice[sl]'hsl_idx).r = r
      rw [hsl_eq]; exact he_r
    have hres := finalComp_exists_rank_of_slice nba σ σs (ambientDec Q) s x i hm
      hk_le hfrozen slF hsl_r
    simpa only [s, x, runMacroState, mRun_succ, mTransition] using hres
  have hex : ∀ d, ∃ p : Fin ((runMacroState nba σ σs w ((n0 + 1) + d)).comps i).arity,
      (((runMacroState nba σ σs w ((n0 + 1) + d)).comps i).rank p).val = r := by
    intro d
    induction d with
    | zero => simpa using hex_base
    | succ d ih =>
      have hN' : N ≤ (n0 + 1) + d := le_trans hn0N (by omega)
      have hNd := hN ((n0 + 1) + d) hN'
      have hk_le : r ≤ dominantRank nba (runMacroState nba σ σs w ((n0 + 1) + d))
          (w ((n0 + 1) + d)) (ambientDec Q) :=
        le_dominantRank_of_mPrio_ge nba _ _ (ambientDec Q) hNd.1
      have hno : ∀ v < r, v ∉ mEvents nba (runMacroState nba σ σs w ((n0 + 1) + d))
          (w ((n0 + 1) + d)) (ambientDec Q) := by
        intro v hv hmem
        exact absurd (dominantRank_le_of_mem_events nba _ _ (ambientDec Q) hmem) (by omega)
      have ⟨p, hp⟩ := ih
      have hrB : r < (runMacroState nba σ σs w ((n0 + 1) + d)).stepPool + σ.m := by
        have h1 : r < (runMacroState nba σ σs w ((n0 + 1) + d)).poolSize := by
          rw [← hp]; exact (((runMacroState nba σ σs w ((n0 + 1) + d)).comps i).rank p).isLt
        have h2 : (runMacroState nba σ σs w ((n0 + 1) + d)).poolSize
            ≤ (runMacroState nba σ σs w ((n0 + 1) + d)).stepPool := by
          rw [MacroState.stepPool]; omega
        have h3 : (runMacroState nba σ σs w ((n0 + 1) + d)).stepPool
            < (runMacroState nba σ σs w ((n0 + 1) + d)).stepPool + σ.m := by
          have := i.isLt; omega
        omega
      have hfrozen := rankShift_allRanks_eq_of_no_events nba σ σs w (n := (n0 + 1) + d)
        (by omega) hrB hk_le hno
      have hstep := exists_comp_rank_succ nba σ σs (ambientDec Q)
        (runMacroState nba σ σs w ((n0 + 1) + d)) (w ((n0 + 1) + d)) i ih hNd.2 hk_le hfrozen
      rw [show (n0 + 1) + (d + 1) = (n0 + 1) + d + 1 from by omega]
      simpa only [runMacroState, mRun_succ, mTransition] using hstep
  have hper : ∀ n, n0 + 1 ≤ n → mRunStabilizationStep nba σ σs w r n i := by
    intro n hn
    have hidx : (n0 + 1) + (n - (n0 + 1)) = n := by omega
    have hNd := hN n (le_trans hn0N (by omega))
    have hk_le : r ≤ dominantRank nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) :=
      le_dominantRank_of_mPrio_ge nba _ _ (ambientDec Q) hNd.1
    have hno : ∀ v < r, v ∉ mEvents nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) := by
      intro v hv hmem
      exact absurd (dominantRank_le_of_mem_events nba _ _ (ambientDec Q) hmem) (by omega)
    obtain ⟨p, hp⟩ := hidx ▸ hex (n - (n0 + 1))
    have hpool : r < (runMacroState nba σ σs w n).poolSize := by
      rw [← hp]; exact (((runMacroState nba σ σs w n).comps i).rank p).isLt
    have hrB : r < (runMacroState nba σ σs w n).stepPool + σ.m := by
      have h2 : (runMacroState nba σ σs w n).poolSize ≤ (runMacroState nba σ σs w n).stepPool := by
        rw [MacroState.stepPool]; omega
      have := i.isLt; omega
    have hfrozen := rankShift_allRanks_eq_of_no_events nba σ σs w (n := n)
      (by omega) hrB hk_le hno
    refine ⟨hk_le, le_of_lt hpool, hno, hNd.2, hfrozen, ⟨p, hp⟩, ?_⟩
    rw [show (mStep nba (runMacroState nba σ σs w n) (w n)).poolSize
        = (runMacroState nba σ σs w n).stepPool from rfl]
    have h2 : (runMacroState nba σ σs w n).poolSize ≤ (runMacroState nba σ σs w n).stepPool := by
      rw [MacroState.stepPool]; omega
    omega
  exact ⟨n0 + 1, hper, hT.2.2.2.1⟩

end LeanNbadet.Determinize
