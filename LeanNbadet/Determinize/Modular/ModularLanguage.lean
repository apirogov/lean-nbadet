/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ModularCorrectness
public import LeanNbadet.Determinize.Modular.Ambient
public import LeanNbadet.Determinize.Modular.SccSetup

/-!
# Modular language capstones

The public language theorems for the abstract modular DPA: the general
SCC-preserving theorem `modular_language_of_nonempty_total`, its canonical
`sccSetup` instance `modular_language_scc`, and the one-tuple regression gate
`mDPA_single_language`.

`modular_language_of_nonempty_total` and `modular_language_scc` are proved
directly in `Modular/ModularCorrectness.lean` from the thesis profile/rank-stabilization
analysis, never-red finiteness, and the checkpoint-König completeness transfer.
The single-tuple gate `mDPA_single_language` is the one-tuple instance of the
same direct theorem.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState

variable {Q Symbol : Type*}

/-- The single-tuple modular DPA with identity merge recognizes the NBA language,
    as the one-tuple instance of the direct modular theorem. -/
theorem mDPA_single_language (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q)
        (identityMergeStrategy Q)) w
      ↔ ωAcceptor.Accepts nba w :=
  modular_language_of_nonempty_total nba (ModularSetup.single (Q := Q))
    (identityMergeStrategy Q) w hne htotal (by
      intro c
      refine ⟨⟨0, by simp [ModularSetup.single]⟩, ?_⟩
      intro q _hq
      exact Set.mem_univ q)

/-- Identity-merge specialization of `modular_language_of_nonempty_total`. -/
theorem modular_language_of_nonempty_total_identity [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) (identityMergeStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  modular_language_of_nonempty_total nba σ (identityMergeStrategy Q) w
    hne htotal hSCC

/-- Safra-merge specialization of `modular_language_of_nonempty_total`. -/
theorem modular_language_of_nonempty_total_safra [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) (safraStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  modular_language_of_nonempty_total nba σ (safraStrategy Q) w hne htotal hSCC

/-- Max-collapse specialization of `modular_language_of_nonempty_total`. -/
theorem modular_language_of_nonempty_total_maxCollapse [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) (maxCollapseStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  modular_language_of_nonempty_total nba σ (maxCollapseStrategy Q) w hne htotal hSCC

/-- Identity-merge specialization of `modular_language_scc`. -/
theorem modular_language_scc_identity [Fintype Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (mDPA nba (sccSetup nba) (ambientDec Q) (identityMergeStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  modular_language_scc nba (identityMergeStrategy Q) w hne htotal

/-- Safra-merge specialization of `modular_language_scc`. -/
theorem modular_language_scc_safra [Fintype Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (sccSetup nba) (ambientDec Q) (safraStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  modular_language_scc nba (safraStrategy Q) w hne htotal

/-- Max-collapse specialization of `modular_language_scc`. -/
theorem modular_language_scc_maxCollapse [Fintype Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (mDPA nba (sccSetup nba) (ambientDec Q) (maxCollapseStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  modular_language_scc nba (maxCollapseStrategy Q) w hne htotal

end LeanNbadet.Determinize
