# Refinement: abstract modular theorem → executable DPA

Status: **implemented and green** (historical plan, kept for provenance).

## Goal

Keep the abstract modular language theorem as the mathematical result and
obtain the executable DPA language theorem by refinement, not by a second
correctness engine.  The executable DPA is a certified implementation; the
abstract proof is primary.

## Implemented refinement chain

- Abstract modular DPA: `MacroState.mDPA` (`Modular/Dpa.lean`).
- Abstract modular language theorem: `modular_language_of_nonempty_total`
  (`Modular/ModularLanguage.lean`), a specialization of the rejecting
  heuristic store.
- Executable modular DPA: `MacroStateE.mDPAE` (`Modular/Exec.lean`) over
  `MacroStateE`.
- Executable heuristic DPA: `nbaToDpa` (`Modular/NbaToDpa.lean`), defined by
  the executable modular DPA over `totalizeStart` and `extSetupE`.
- Correspondence: `MacroStateECorr` / `EComponentCorr`
  (`Modular/Exec.lean`) and the executable family correspondence in
  `Modular/HeuristicSoundness/`.
- Acceptance congruence: `dpa_accepts_congr_prioSeq`
  (`Automata/Acceptance.lean`).

The refinement obligations are discharged as follows:

| Obligation | Result |
|---|---|
| R1. State correspondence | `MacroStateECorr` / `EComponentCorr` relate abstract and executable macro-states component-wise, including pool size, arity, sets, ranks, buffer, and store. |
| R2. Transition/priority compatibility | `mDPAE_language` and the family correspondence prove the executable priority sequence equals the abstract one at every step. |
| R3. Executable language corollary | The equality of priority sequences plus `dpa_accepts_congr_prioSeq` yields the executable language theorem directly from the abstract one. |
| R4. Canonical heuristic entry point | `nbaToDpa_prioSeq_eq_mDPA` proves the canonical entry point has the abstract priority sequence, so `nbaToDpa_language` is a specialization of `mDPAE_language`, not an independent theorem. |

`nbaToDpa_language_eq` restates the result at the CSLib `ωAcceptor.language`
level.  `nbaToDpaWithOptions` keeps the heuristic dispatch while preserving the
same refinement route.

## Result

There is one correctness engine
(`modular_language_of_nonempty_total`, itself an instance of the generic
heuristic engine) and one executable correspondence layer.  The executable
capstones are corollaries, not a second proof development.

## Constraints retained

- No `sorry`, custom axioms, `native_decide`, heartbeat overrides, or
  `lake clean`.
- `lake build` after every `.lean` edit; `scripts/check-quality.sh` at
  milestones.
- The abstract modular theorem remains the public mathematical result.
