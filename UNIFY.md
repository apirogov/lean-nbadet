# Unify base, modular, and heuristic constructions

Status: **implemented and green** (historical plan, kept for provenance).
Branch: `unify/store-parametric`.

## Goal

One store-parametric rule framework proves the language theorem for:

- the base construction (single tuple, empty store);
- the modular construction (arbitrary SCC-preserving setup, rejecting store);
- the heuristic construction (admissible dispatch, background store).

No `sorry`, `native_decide`, custom axioms, or heartbeat overrides.  Every
public capstone that existed before the unification is still available.

## Implemented result

- `HeuristicData` carries `AdmissibleRuleCases` and `FamilyFacts` instead of a
  hardcoded background-store assumption.
- `heuristicDPAFam_language_of_admissible` accepts explicit rule cases and
  family facts.  `backgroundFamilyFacts` packages the background-store
  instance.
- `rejectingFamilyRules` and `rejectingFamilyFacts` package the rejecting
  instance, so `modular_language_of_nonempty_total` is a direct specialization
  of the generic engine for the rejecting store.
- The base construction is the single-tuple specialization of the modular
  theorem.  `determinizeG_accepts`, `determinizeG_accepts_iff_any`, and
  `determinizeE_accepts_iff` are derived through the single-tuple bridge
  (`Modular/SingleBridge.lean`); there is no separate base soundness engine.
- The executable mirror is bridged by priority-sequence congruence.  The
  canonical consumer path is `nbaToDpa` in `Modular/NbaToDpa.lean`.

The former parallel arbitrary-start engine, pool/profile capstone, `…From`
modules, `GlobalProfileMono`, and the old tail-transfer modules are no longer
in the tree.  Their shared facts either moved into the generic engine or into
the small supporting modules still listed in `THESIS_MAP.md`.  This document
does not name them as current modules.

## Store rules

`RawState` is store-parametric.  The store policy is a `StoreRule`; the
current instances are:

| Instance | `init` | `step` | `relocate` |
|---|---|---|---|
| `emptyStoreRule` | `∅` | `∅` | `∅` |
| `backgroundStoreRule A` | `st ∩ A` | `setImage st x ∩ A` | `st` |
| `rejectingStoreRule` | `id` | `setImage st x` | `(st \ W₀) ∪ (Wᵢ \ U)` |

The per-tuple component rule is a separate `ComponentRule`, dispatched by
`RuleKind` (`standardRule`, `deterministicRule`, `acceptingBreakpointRule`).
Admissibility is an explicit structure (`AdmissibleRuleCases` /
`AdmissibleFamily`): a deterministic rule is allowed only on a deterministic
responsibility, and the accepting-breakpoint rule only on an all-accepting
responsibility.

## Architecture

```
RuleDefs / StoreRule
        |
        v
StoreFacts nba σ st          -- init tracking, step tracking, reachability
        |
        v
AdmissibleFamily nba σ p     -- rule cases + store facts
        |
        v
HeuristicComposition/Generic -- ONE language engine
        |
        +-- backgroundStoreRule A -> heuristicDPAFam_language(_total_any)
        +-- rejectingStoreRule    -> modular_language_of_nonempty_total
        +-- emptyStoreRule        -> single-tuple/base regression gate
        |
        v
executable correspondence -> mDPAE / executableHeuristic -> nbaToDpa
```

`mDPA` and `determinizeG` remain as compatibility/executable views; their
language theorems are derived from the framework, not from a second engine.

## What remains

Nothing in the store-hook plan is still open.  The former separate phase
"unify base and modular single-tuple" was completed:
`mDPA_single_accepts_iff_determinizeG` and
`mDPA_single_any_accepts_iff_determinizeG` prove acceptance equivalence for
the identity strategy and for every compatible strategy pair.

The only remaining upstream work is the CSLib naming/PR discussion tracked in
`PLAN.md` (WP-UPSTREAM).  Optional code cleanup is also listed there; it is
not required for any language theorem.

## Constraints

- Build after every `.lean` edit; inspect the build log rather than rebuilding
  repeatedly.
- Run `scripts/check-quality.sh` at milestones and before every commit.
- Never run `lake clean`.
- If a new instance cannot be discharged, stop at the last green commit and
  record the failing invariant here; do not delete anything first.
