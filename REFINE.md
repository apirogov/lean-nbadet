# Refinement plan: abstract modular theorem → executable DPA

## Goal

Keep the abstract modular language theorem as the mathematical result and
obtain the executable DPA language theorem by refinement, not by a second
correctness engine.  The executable DPA is a certified implementation; the
abstract proof is primary.

## Current state

- Abstract modular DPA: `MacroState.mDPA` over `MacroState` (in `Modular/Dpa.lean`).
- Abstract language theorem: `modular_language_of_nonempty_total`
  (`Modular/ModularLanguage.lean`), now a specialization of the rejecting
  heuristic engine.
- Executable modular DPA: `MacroStateE.mDPAE` (`Modular/Exec.lean`) over
  `MacroStateE`.
- Executable heuristic DPA: `nbaToDpa` (`Modular/NbaToDpa.lean`), defined by
  `familyDPAEFaithfulStrategy`.
- Existing correspondence: `MacroStateECorr` / `EComponentCorr`
  (`Modular/Exec.lean`), `Packaging.StrategyCorr`
  (`Correctness/ExecCorr.lean`).
- Acceptance congruence: `dpa_accepts_congr_prioSeq`
  (`Automata/Acceptance.lean`).

## Refinement obligations

### R1. State correspondence

Generalize `MacroStateECorr` into a relation between the abstract modular state
(`MacroState` / `RawState`) and the executable state (`MacroStateE` /
`FamStateE`):

- same pool size;
- component-wise arity, sets, and rank values;
- buffer/store agreement.

Keep `MacroStateECorr` as the witness and add any missing glue for `FamStateE`.

### R2. Transition/priority compatibility

For corresponding states, show that `mDPA` and `mDPAE` have the same priority at
every step.  This is the pointwise lemma

```
(mDPA nba σ dec σs).prioSeq w = (mDPAE startE δ F σsE σ).prioSeq w
```

using the existing `mDPAE_run_corr` / `mPrioE_eq` facts and the abstract
priority bridge `mPrioE_eq` if available.

### R3. Executable language as corollary

Use `dpa_accepts_congr_prioSeq` to obtain

```
ωAcceptor.Accepts (mDPAE startE δ F σsE σ) w ↔ ωAcceptor.Accepts nba w
```

from `modular_language_of_nonempty_total`.  No second soundness/completeness
proof.

### R4. Canonical heuristic entry point

Show `nbaToDpa` is priority-equivalent to `mDPAE` for the canonical setup and
then state `nbaToDpa_language` as a specialization of the refined executable
theorem, not as an independent correctness theorem.

## Constraints

- No `sorry`, custom axioms, `native_decide`, heartbeat overrides, or `lake clean`.
- `lake build` after every `.lean` edit; `scripts/check-quality.sh` at milestones.
- Commit each green milestone.
- If the correspondence does not go through, report the exact failing lemma
  instead of leaving a broken tree.

## Deliverable

A small refinement layer proving that the executable DPA is an implementation
of the abstract modular DPA, with the abstract modular language theorem as the
only correctness engine and the executable language theorem as its corollary.
