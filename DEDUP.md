# Deduplicating per-rule transfer and tail analysis

## Goal

Replace the near-duplicate standard / deterministic / breakpoint transfer and
tail-analysis lemmas by one rule-parametric engine, with small rule-specific
obligations.  This is the remaining large proof mass after the store-hook
unification.

## Duplication found

Parallel per-rule lemmas in:

- `Generic/DetTransfer/Core.lean`: `heuristicDetChildSlot`,
  `heuristicDetGoodSetNotSnew`, `heuristicDetRelocRankKPosition`,
  `heuristicDetRegimeOfTailCompleteFamOld`, `heuristicDetCompRankSetPred`, …
- `Generic/BreakpointTransfer/Core.lean`: `heuristicBreakpointChildSlot`,
  `heuristicBreakpointGoodSetNotLast`, `heuristicBreakpointRelocSetLeft/Right`,
  `heuristicBreakpointGoodPred`, `heuristicBreakpointRightCore`, …
- `Generic/Composition/Core.lean`: standard/composition counterparts.
- `Generic/Soundness/Analysis.lean`: `detRunRankNonincreaseFromOfRule` vs
  `heuristicBreakpointRankFrom`, `detTailSoundFamOfTracked` vs
  `heuristicBreakpointTailSoundFamOfTracked`, …

The statements differ only in the rule-specific slot shape: the standard and
breakpoint rules split each entry into left/right children, while the
deterministic rule keeps one inherited-rank successor per position.

## Interface: `ChildSlotSpec`

Introduce a small specification of the rule's child-slot relation:

```lean
structure ChildSlotSpec (rule : ComponentRule Q Symbol) where
  /-- The relocated rightmost slot for a source position. -/
  slotOf : ℕ → ℕ
  /-- The relocated slot of a reduced successor is the source position's set. -/
  slot_mem : ∀ {poolSize} (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (j : Fin c.arity) {q : Q} (hq : q ∈ c.reducedSucc nba j x),
      q ∈ (rule.step nba c x off poolSize' h).sets ⟨slotOf j.val, by omega⟩
  /-- The slot's rank is fresh. -/
  slot_rank : ∀ (j : Fin c.arity),
    ((rule.step nba c x off poolSize' h).rank ⟨slotOf j.val, by omega⟩).val
      = poolSize + off + j.val
```

`slotOf` is `j` for deterministic, `2*j` or `2*j+1` for standard/breakpoint.

The spec lets one prove the child-slot fact, good-set membership, and final
component rank equality once, with the three instances supplying the arithmetic.

## Work items

### D1. Prove the spec instances

- standard: `slotOf j = 2*j+1` (right child), using `MComponent.stepSet` and
  `standardRelocate` facts.
- deterministic: `slotOf j = j`, using `deterministicComponentRule.step`.
- accepting breakpoint: `slotOf j = 2*j` or `2*j+1`, using the same
  `acceptingBreakpointComponentRule` shape.

Commit `Add ChildSlotSpec and its three rule instances`.

### D2. Replace per-rule child-slot and good-set lemmas

Prove one generic `heuristicChildSlot` from `ChildSlotSpec`, then replace:

- `heuristicDetChildSlot`
- `heuristicBreakpointChildSlot`
- the standard child-slot in `Composition/Core`

with the generic statement.  Likewise genericize:

- `heuristicDetGoodSetNotSnew` / `heuristicBreakpointGoodSetNotLast`
- `heuristicDetRelocRankKPosition`
- `heuristicDetRankIdxLtGrpMaxOfLastHne`
- `heuristicBreakpointRankIdxLtGrpMaxOfLastHne`

Commit `Unify per-rule child-slot and good-set lemmas`.

### D3. Deduplicate the tail-soundness case splits

Generalize the per-rule tail-soundness obligations to a `RuleTailSpec` extending
`ChildSlotSpec` with the signal/green facts needed by `detTailSoundFamOfTracked`
and `heuristicBreakpointTailSoundFamOfTracked`.  Replace the three tail-sound
engines by one rule-parametric proof with rule-specific signal obligations.

Commit `Unify tail-soundness case splits`.

### D4. Apply to rank stabilization / profile monotonicity

Use the same spec to share `ProfileMono/Mhpsi`, `RankStabilization/Core`, and
`Engine/Core` case splits, replacing per-rule rank-profile and stabilization
lemmas by the generic forms.

Commit `Deduplicate rank stabilization and profile monotonicity`.

### D5. Delete the superseded per-rule modules

After the generic engine is used by `heuristicDPAFam_language_of_admissible` and
the executable entry points, remove the per-rule `DetTransfer/Core` and
`BreakpointTransfer/Core` specializations, keeping only the generic spec
instances.

Commit `Delete duplicated per-rule transfer engines`.

## Expected reduction

About **10–15k lines**, from the per-rule child-slot, good-set, tail-soundness,
and stabilization duplications.  No change to public language theorems.

## Constraints

Build after every `.lean` edit, `scripts/check-quality.sh` at milestones, no
`sorry`/`native_decide`/heartbeat overrides/`lake clean`.  Commit each green
milestone.  If a rule instance cannot be discharged, report the exact failing
slot/rank goal rather than forcing a false spec.
