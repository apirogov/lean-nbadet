/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.LineageStep
public import LeanNbadet.Determinize.Correctness.Completeness.E2

/-! # Right-side no-entry on the fixed tuple -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- **Access lemma for the relocated pre-slice.**  Positions `n` below the
    step pre-slice length keep their rank; their set is the step set with the
    wrongly-placed part `Wᵢ` removed (`mReloc_toPreSlice`). -/
lemma mReloc_toPreSlice_getElem_lt (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (n : ℕ)
    (hn : n < ((mStep nba s x).comps i).toPreSlice.length) :
    ((mReloc nba s x).comps i).toPreSlice[n]'
        (by
          rw [mReloc_toPreSlice, List.length_append]
          have hmap : ((((mStep nba s x).comps i).toPreSlice).map
              (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))).length
              = ((mStep nba s x).comps i).toPreSlice.length := List.length_map _
          omega) =
      (⟨(((mStep nba s x).comps i).toPreSlice[n]'hn).s
          \ Relocate.Wi σ (mStep nba s x).comps i,
        (((mStep nba s x).comps i).toPreSlice[n]'hn).r⟩ : PreEntry Q) := by
  have hlen : ((((mStep nba s x).comps i).toPreSlice).map
      (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))).length
      = ((mStep nba s x).comps i).toPreSlice.length := List.length_map _
  have hEq := mReloc_toPreSlice (nba := nba) (σ := σ) (s := s) (x := x) i
  refine (getElem_congr_coll (i := n) hEq).trans ?_
  refine (List.getElem_append_left (h := by rw [hlen]; exact hn)).trans ?_
  exact List.getElem_map _

/-- **The rank-`k` right-child entry in the relocated pre-slice.**  The unique
    pre-position with rank `k` is the right child of the rank-`k` position
    `rIdx`; its set is `rightChild · \ Wᵢ`. -/
lemma mReloc_rightChild_rankK (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {k : ℕ}
    (rIdx : Fin ((s.comps i).arity))
    (hrIdx : (((s.comps i).rank rIdx).val) = k) :
    ∃ (a : ℕ) (ha : a < ((mReloc nba s x).comps i).toPreSlice.length),
      a = (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (rIdx, (1 : Fin 2))).val
      ∧ (((mReloc nba s x).comps i).toPreSlice[a]'ha).r = k
      ∧ (((mReloc nba s x).comps i).toPreSlice[a]'ha).s
          = MComponent.rightChild nba (s.comps i) rIdx x
              \ Relocate.Wi σ (mStep nba s x).comps i := by
  classical
  obtain ⟨hp, hrank⟩ := mStep_rightChild_rank nba σ s x i rIdx
  obtain ⟨_, hset⟩ := mStep_rightChild_set nba σ s x i rIdx
  refine ⟨_, ?_, rfl, ?_, ?_⟩
  · rw [mReloc_toPreSlice, List.length_append]
    have hmap : ((((mStep nba s x).comps i).toPreSlice).map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))).length
        = ((mStep nba s x).comps i).toPreSlice.length := List.length_map _
    omega
  · rw [mReloc_toPreSlice_getElem_lt nba σ s x i _ hp]
    exact hrank.trans hrIdx
  · rw [mReloc_toPreSlice_getElem_lt nba σ s x i _ hp]
    exact congrArg (fun t => t \ Relocate.Wi σ (mStep nba s x).comps i) hset

end LeanNbadet.Determinize
