/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Automata.Dpa
public import LeanNbadet.Prelim.ReducedSplitTree
public import LeanNbadet.Determinize.Component
public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.MergeTheory
public import LeanNbadet.Determinize.Normalize
public import LeanNbadet.Determinize.PruneFacts
public import LeanNbadet.Determinize.ComponentOf
public import LeanNbadet.Determinize.Exec
public import LeanNbadet.Determinize.Examples
public import LeanNbadet.Determinize.StateCount
public import LeanNbadet.Determinize.Modular
public import LeanNbadet.Determinize.Correctness.Hpsi
public import LeanNbadet.Determinize.Correctness.Soundness
public import LeanNbadet.Determinize.Correctness.Packaging
public import LeanNbadet.Determinize.Correctness.Completeness

/-!
# LeanNbadet — NBA → DPA determinization (Pirogov's thesis)

Root of the library; imports every module.  Thesis locations are cited as
`det:<line>` (`determinization.tex`), `opt:<line>` (`optimizations.tex`) and
`prelim:<line>` (`preliminaries.tex`); the design decisions and the deviation
register are in `DEVIATIONS.md`.

## Contents
- `Automata/Dpa`: transition-based DPA with min-even acceptance (D1/D2).
- `Prelim/*`: König's lemma and the reduced split-tree oracle.
- `Determinize/*`: pipeline (`step`/`prune`/`merge`/`normalize`), executable
  mirror, size counting, examples; `Determinize/Modular/*` is the separate
  optimizing construction (macro-states, transition, DPA packaging).
- `Determinize/Correctness/*`: σ-general soundness (`lem:nba_to_dpa`),
  completeness (`lem:dpa_to_nba`), packaging and the language theorems.
-/

@[expose] public section
