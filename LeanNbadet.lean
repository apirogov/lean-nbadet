import LeanNbadet.Automata.Dpa
import LeanNbadet.Prelim.ReducedSplitTree
import LeanNbadet.Determinize.MacroState
import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.MergeTheory
import LeanNbadet.Determinize.Normalize
import LeanNbadet.Determinize.PruneFacts
import LeanNbadet.Determinize.ComponentOf
import LeanNbadet.Determinize.Exec
import LeanNbadet.Determinize.Examples
import LeanNbadet.Determinize.StateCount
import LeanNbadet.Determinize.Modular
import LeanNbadet.Determinize.ModularDpa
import LeanNbadet.Determinize.Correctness.Hpsi
import LeanNbadet.Determinize.Correctness.Soundness
import LeanNbadet.Determinize.Correctness.Packaging
import LeanNbadet.Determinize.Correctness.Completeness

/-!
# LeanNbadet — NBA → DPA determinization (Pirogov's thesis)

Root of the library; imports every module.  Thesis locations are cited as
`det:<line>` (`determinization.tex`), `opt:<line>` (`optimizations.tex`) and
`prelim:<line>` (`preliminaries.tex`); the design decisions and the deviation
register are in `DEVIATIONS.md`.

## Contents
- `Automata/Dpa`: transition-based DPA with min-even acceptance (D1/D2).
- `Prelim/*`: König's lemma and the reduced split-tree oracle.
- `Determinize/*`: pipeline (`step`/`prune`/`merge`/`normalize`), modular
  macro-states, executable mirror, size counting, examples.
- `Determinize/Correctness/*`: σ-general soundness (`lem:nba_to_dpa`),
  completeness (`lem:dpa_to_nba`), packaging and the language theorems.
-/
