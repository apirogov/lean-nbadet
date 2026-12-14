# Per-rule transfer deduplication: implementation note

Status: **partially implemented, stopped deliberately** (historical plan).
The generic child-slot engine is in the tree; the proposed tail-soundness
interface was rejected.

## Goal

Replace the near-duplicate standard / deterministic / breakpoint transfer
lemmas by one rule-parametric engine with small rule-specific obligations.

## Implemented: `ChildSlotSpec`

`Generic/ChildSlot.lean` defines `ChildSlotSpec`, a small description of a
component rule's child geometry:

- `branchCount` and `slotOf : ℕ → Fin branchCount → ℕ`;
- every reduced successor lies in some child slot;
- a child slot either inherits the source rank or carries the position's fresh
  rank.

The three current instances are `standardChildSlotSpec`,
`deterministicChildSlotSpec`, and `acceptingBreakpointChildSlotSpec`.  The
generic lemma `heuristicChildSlotOfSpec` proves the child-slot membership and
relocated-slot position once.  The standard, deterministic, and breakpoint
transfer modules now call that generic lemma instead of repeating the
arithmetic (`heuristicChildSlotOfStandard`, `heuristicDetChildSlot`,
`heuristicBreakpointChildSlot`).

This part removed the duplicated child-slot proofs without changing any public
statement.

## Rejected: a uniform `RuleTailSpec`

The next proposed step was a `RuleTailSpec` extending `ChildSlotSpec` with
shared signal/green facts, so that the deterministic and breakpoint tail
engines could be replaced by one case split.

That interface was investigated and rejected as not derivable: the
deterministic rule's tail argument uses a frozen tracked set and inherited
ranks, while the accepting-breakpoint rule needs the acceptance-aware green
signal, the background store, and the relocation wall.  The rule-specific
conclusions do not follow from a common set of slot/signal fields.  Forcing
the abstraction would either hide the missing hypotheses or require
rule-specific axioms.

Consequences:

- the deterministic and breakpoint tail engines remain separate
  (`detTailSoundFamOfTracked` and
  `heuristicBreakpointTailSoundFamOfTracked`);
- rank stabilization and profile monotonicity keep their rule-specific
  branches;
- the per-rule transfer modules are **not** deleted.

This is intentional, not unfinished work.  Do not re-attempt a single
`RuleTailSpec` without a new mathematical argument.

## Current result

- Child-slot geometry: one generic engine plus three arithmetic instances.
- Tail soundness: three rule-specific engines, sharing the generic composition
  and profile layers.
- Public language theorems: unchanged and green.

## Constraints retained

Build after every `.lean` edit, run `scripts/check-quality.sh` at milestones,
and do not introduce `sorry`/`native_decide`/heartbeat overrides.  If a new
rule instance cannot be discharged, report the exact failing slot/rank goal
rather than forcing a false spec.
