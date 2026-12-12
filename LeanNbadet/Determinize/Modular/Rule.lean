/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFamily
public import LeanNbadet.Determinize.Modular.Exec

/-!
# Per-tuple heuristic rules

The shared rule-kind vocabulary and the abstract family selected by a per-tuple
rule dispatch. Abstract and executable interpreters both use this module.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec

/-! ## Rule kinds and the executable family mirror -/

/-- The per-tuple component-rule kinds of the SCC heuristics. -/
inductive RuleKind where
  /-- The standard Muller–Schupp rule (split into accepting/non-accepting
      children, ordinary prune signals). -/
  | standardRule
  /-- The deterministic-SCC rule: no splitting, inherited ranks, and green
      ranks whose set contains an accepting state. -/
  | deterministicRule
  /-- The legacy breakpoint rule used by the regression probes: standard
      splitting, every surviving rank green, and store deferral/release on
      relocation. -/
  | legacyBreakpointRule
  /-- The thesis accepting-breakpoint rule: acceptance-aware green signals,
      `removeWrong`/deferred incoming states on nonempty tuples, and release of
      `store ∩ prt` at a breakpoint. -/
  | acceptingBreakpointRule
deriving DecidableEq, Repr

/-- Executable family macro-state: a shared rank pool, one executable slice per
    tuple, and the unranked store.  The mirror of `RawState` for a
    `PluginFamily` whose store rule is `emptyStoreRule`. -/
structure FamStateE (Q : Type*) [DecidableEq Q] (σ : SetupE Q) where
  /-- Size of the shared rank pool. -/
  poolSize : ℕ
  /-- The per-tuple slices, in rank-token order. -/
  comps : Fin σ.m → ESlice Q
  /-- States deferred by the breakpoint rule. -/
  store : Finset Q

/-- Decidable equality of executable family states (for `by decide`). -/
instance {Q : Type*} [DecidableEq Q] (σ : SetupE Q) :
    DecidableEq (FamStateE Q σ) :=
  fun a b =>
    if h : a.poolSize = b.poolSize ∧ a.comps = b.comps ∧ a.store = b.store then
      isTrue (by cases a; cases b; simp_all)
    else isFalse (by intro hc; exact h ⟨hc ▸ rfl, hc ▸ rfl, hc ▸ rfl⟩)

/-- The all-deterministic abstract family over an executable setup. -/
noncomputable def allDetPlugin {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) : PluginFamily Q Symbol σ.toSetup :=
  deterministicPluginFamily σ.toSetup

@[simp] lemma allDetPlugin_ruleOf {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (i : Fin σ.m) :
    (allDetPlugin (Symbol := Symbol) σ).component.ruleOf i = deterministicComponentRule := rfl

@[simp] lemma allDetPlugin_store {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) :
    (allDetPlugin (Symbol := Symbol) σ).store = emptyStoreRule := rfl

/-- The all-standard abstract family over an executable setup. -/
noncomputable def allStdPlugin {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) : PluginFamily Q Symbol σ.toSetup :=
  PluginFamily.ofPlugin (basePlugin (Q := Q) (Symbol := Symbol))

@[simp] lemma allStdPlugin_ruleOf {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (i : Fin σ.m) :
    (allStdPlugin (Symbol := Symbol) σ).component.ruleOf i = standardComponentRule := rfl

@[simp] lemma allStdPlugin_store {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) :
    (allStdPlugin (Symbol := Symbol) σ).store = emptyStoreRule := rfl

/-- The abstract family selected by an arbitrary per-tuple assignment of
executable rule kinds.  Standard, deterministic, and the corrected
acceptance-aware breakpoint rule on the tuple's responsibility are the sound
thesis rules; the `legacyBreakpointRule` branch is kept only so the
regression probes typecheck and is excluded from the executable correctness
theorem.  The unmanaged store is the thesis all-state background store. -/
noncomputable def kindFamily {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) :
    PluginFamily Q Symbol σ.toSetup where
  component :=
    { ruleOf := fun i =>
        match kinds i with
        | .standardRule => standardComponentRule
        | .deterministicRule => deterministicComponentRule
        | .legacyBreakpointRule => breakpointComponentRule
        | .acceptingBreakpointRule =>
            acceptingBreakpointComponentRule (σ.toSetup.prt i) }
  store := backgroundStoreRule (Set.univ : Set Q)

@[simp] lemma kindFamily_store {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) :
    (kindFamily (Symbol := Symbol) σ kinds).store =
      backgroundStoreRule (Set.univ : Set Q) := rfl

@[simp] lemma kindFamily_ruleOf_standard {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m)
    (h : kinds i = .standardRule) :
    (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
      standardComponentRule := by
  unfold kindFamily
  simp [h]

@[simp] lemma kindFamily_ruleOf_deterministic {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m)
    (h : kinds i = .deterministicRule) :
    (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
      deterministicComponentRule := by
  unfold kindFamily
  simp [h]

@[simp] lemma kindFamily_ruleOf_breakpoint {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m)
    (h : kinds i = .legacyBreakpointRule) :
    (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
      breakpointComponentRule := by
  unfold kindFamily
  simp [h]

@[simp] lemma kindFamily_ruleOf_acceptingBreakpoint {Q Symbol : Type*}
    [DecidableEq Q] (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m)
    (h : kinds i = .acceptingBreakpointRule) :
    (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
      acceptingBreakpointComponentRule (σ.toSetup.prt i) := by
  unfold kindFamily
  simp [h]

end LeanNbadet.Determinize
