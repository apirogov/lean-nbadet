/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFamily
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.DeterministicSCC
public import LeanNbadet.Determinize.Modular.FamilyProfile
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Infrastructure
public import LeanNbadet.Determinize.Modular.FamilyBounds

/-!
# Obligations-based admissibility of per-tuple heuristic families

This module is the abstract counterpart of the executable admissibility
interface.  A `RuleObligations` bundle records the rule-generic structural facts
that the tracking, reachability, rank-origin, and signal analyses need from one
component rule; it does not enumerate rule kinds, so a refinement such as smart
successor selection only has to discharge the same obligations.  A
`RuleAnalysis` bundle records the per-rule soundness-condition and
completeness-condition transfer conclusions.  `AdmissibleFamily` combines these with the
store-parametric `FamilyFacts` hook.

`AdmissibleRuleCases` is retained as the concrete dispatch witness for the
three thesis rules (standard, deterministic-SCC, accepting breakpoint); it is
used only to build `AdmissibleFamily` instances and never as the language
theorem hypothesis.

This module is imported by `LeanNbadetExec/HeuristicComposition/Executable`
and the top-level aggregator.
It depends on `FamilyProfile` for the profile API, so it is not a lightweight,
dependency-free interface.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

/-- Store- and rule-specific facts consumed by the generic heuristic analysis.
    Each concrete family (background, rejecting, empty) supplies these. -/
structure FamilyFacts (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) : Prop where
  /-- The initial family state tracks exactly the NBA start states. -/
  init_tracked : (RawState.initFam p.store nba σ).Tracked = nba.start
  /-- One run step preserves the tracked set.  Stated on the run (rather than
      on an arbitrary raw state) because the empty store only has an empty
      `store` field along its run. -/
  tracked_step : ∀ [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) {q q' : Q},
    q ∈ (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).Tracked →
    nba.Tr q (w n) q' →
      q' ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w (n + 1)).Tracked
  /-- Every tracked run state is reachable from an NBA start state. -/
  reach : ∀ [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) {q : Q},
    q ∈ (RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n).Tracked →
      ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
        (∀ k < n, nba.Tr (u k) (w k) (u (k + 1))) ∧ u n = q
  /-- Along the run, the store step is the successor image. -/
  step_eq_image : ∀ [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ),
    (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).stepStoreFam p nba (w n)
      = nba.setImage ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).store) (w n)
  /-- Along the run, the store carrier is the store itself. -/
  carrier_eq : ∀ [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ),
    p.store.carrier ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).stepStoreFam p nba (w n))
      = (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).stepStoreFam p nba (w n)

/-- Rule-generic structural obligations for one tuple rule.

These obligations describe the interaction of a rule with stepping, store-aware
relocation, rank origin, and prune signals.  They are deliberately phrased
without naming the rule, so every sound refinement (including successor
selection policies) can satisfy them. -/
structure RuleObligations (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (i : Fin σ.m) : Prop where
  /-- The stepped tuple is the successor image of the current tuple. -/
  step_Qt : ∀ (s : RawState Q σ) (x : Symbol),
    (s.stepCompFam p nba x i).Qt = nba.setImage (s.comps i).Qt x
  /-- The relocated tuple stays inside its responsibility set. -/
  reloc_Qt_subset_prt : ∀ (s : RawState Q σ) (x : Symbol),
    (s.relocCompFam p nba x i).Qt ⊆ σ.prt i
  /-- Relocated states come from the stepped tuple or the relocation wall. -/
  reloc_Qt_subset_step_or_wall : ∀ (s : RawState Q σ) (x : Symbol),
    (s.relocCompFam p nba x i).Qt ⊆
      (s.stepCompFam p nba x i).Qt ∪ s.WallFam p nba x
  /-- A stepped successor staying in the responsibility set is relocated. -/
  reloc_mem_of_mem_step_of_mem_prt : ∀ (s : RawState Q σ) (x : Symbol) {q' : Q},
    q' ∈ (s.stepCompFam p nba x i).Qt → q' ∈ σ.prt i →
      q' ∈ (s.relocCompFam p nba x i).Qt
  /-- A new rightmost state is relocated or deferred to the store. -/
  new_mem_reloc_or_store : ∀ (s : RawState Q σ) (x : Symbol) {q : Q},
    q ∈ s.SnewFam p nba x i →
      q ∈ (s.relocCompFam p nba x i).Qt ∨ q ∈ (s.relocStateFam p nba x).store
  /-- Every state released from the store enters some relocated tuple. -/
  released_mem_reloc : ∀ (s : RawState Q σ) (x : Symbol) {q : Q},
    q ∈ ⋃ j, (s.relocCompStoreFam p nba x j).2.2 →
      ∃ j, q ∈ (s.relocCompFam p nba x j).Qt
  /-- Deferred states come from the stepped tuple or the new set. -/
  deferred_subset_step_or_new : ∀ (s : RawState Q σ) (x : Symbol),
    (s.relocCompStoreFam p nba x i).2.1 ⊆
      (s.stepCompFam p nba x i).Qt ∪ s.SnewFam p nba x i
  /-- Current component ranks survive into the stepped pre-slice. -/
  step_rank_mem : ∀ (s : RawState Q σ) (x : Symbol) (j : Fin (s.comps i).arity),
    ((s.comps i).rank j).val ∈ (s.stepCompFam p nba x i).toPreSlice.map (·.r)
  /-- Current component ranks survive into the relocated pre-slice. -/
  reloc_rank_mem : ∀ (s : RawState Q σ) (x : Symbol) (j : Fin (s.comps i).arity),
    ((s.comps i).rank j).val ∈ (s.relocCompFam p nba x i).toPreSlice.map (·.r)
  /-- The red signal of the rule is the prune red set. -/
  red_signal : ∀ (pr : PruneResult Q),
    (((p.component.ruleOf i).signals nba pr).2) = pr.red
  /-- A green signal rank appears in the pruned slice. -/
  green_signal_mem_slice : ∀ [Fintype Q] (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ},
    r ∈ (((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).1) →
      r ∈ (s.pruneCompFam p nba x dec i).slice.map (·.r)
  /-- Observable signal ranks stay below the next rank pool. -/
  signal_bounded : ∀ [Fintype Q] (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (r : ℕ),
    r ∈ (((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).1) ∨
      r ∈ (((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).2) →
      r < s.stepPool + σ.m
  /-- A deterministic rule is only used on a deterministic responsibility. -/
  det_region : ∀ (_x : Symbol), p.component.ruleOf i = deterministicComponentRule →
    DeterministicOnIn nba (σ.prt i)

/-- Per-rule soundness-condition and completeness-condition transfer obligations.

The `soundnessCondition` field is exactly the conclusion of a rule-specific
soundness analysis: an accepting NBA run settling in the tuple's responsibility
set yields a `SoundnessConditionFam` witness.  The `completenessCondition` field
is the matching completeness transfer.  A new rule supplies its own proofs of
these fields, so the language theorem is closed once and for all. -/
structure RuleAnalysis (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (i : Fin σ.m) : Prop where
  /-- Settling in the tuple's responsibility set yields a soundness-condition witness. -/
  soundnessCondition : ∀ [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {u : ℕ → Q} (N : ℕ),
    u 0 ∈ nba.start → (∀ n, nba.Tr (u n) (w n) (u (n + 1))) →
    (∃ᶠ n in atTop, u n ∈ nba.accept) →
    (∀ n ≥ N, u n ∈ σ.prt i) →
    ∃ M, SoundnessConditionFam p nba dec σs w i M
  /-- A completeness-condition witness for the tuple yields an accepting NBA run. -/
  completenessCondition : ∀ [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j r : ℕ),
    nba.start.Nonempty →
    (∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') →
    CompletenessConditionFam p nba dec σs w i j r → ωAcceptor.Accepts nba w

/-- Obligations-based admissibility of a plugin family: the store-parametric
`FamilyFacts` hook, per-rule structural obligations, and per-rule analyses. -/
structure AdmissibleFamily (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) : Prop extends FamilyFacts nba σ p where
  /-- Per-rule structural obligations. -/
  rules : ∀ i : Fin σ.m, RuleObligations nba σ p i
  /-- Per-rule soundness-condition and completeness-condition transfers. -/
  analysis : ∀ i : Fin σ.m, RuleAnalysis nba σ p i

/-- Rule-dispatch admissibility, independent of the store implementation.

This is the concrete witness that the three thesis rules satisfy the
obligations; it is not a hypothesis of the language theorem. -/
structure AdmissibleRuleCases (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) : Prop where
  /-- Per-tuple rule dispatch. -/
  ruleCases : ∀ i : Fin σ.m,
    p.component.ruleOf i = standardComponentRule ∨
      (p.component.ruleOf i = deterministicComponentRule ∧
        DeterministicOnIn nba (σ.prt i)) ∨
      (p.component.ruleOf i = acceptingBreakpointComponentRule (σ.prt i) ∧
        σ.prt i ⊆ nba.accept)

/-- The standard and deterministic component rules are distinct. -/
lemma standardComponentRule_ne_deterministic {Q Symbol : Type*}
    (nba : NA.Buchi Q Symbol) (x : Symbol) :
    standardComponentRule (Q := Q) (Symbol := Symbol) ≠
      deterministicComponentRule := by
  intro heq
  let c : MComponent Q 1 :=
    { arity := 1
      sets := fun _ => ∅
      rank := fun _ => ⟨0, by omega⟩
      rank_injective := by intro a b _; exact Subsingleton.elim _ _
      disjoint := by intro a b _; simp }
  have hc : 1 + 0 + c.arity ≤ 2 := by simp [c]
  have ha := congrArg (fun rule : ComponentRule Q Symbol =>
    (rule.step nba c x 0 2 hc).arity) heq
  simp [standardComponentRule, deterministicComponentRule, MComponent.step, c] at ha

/-- The accepting breakpoint and deterministic component rules are distinct. -/
lemma acceptingBreakpointComponentRule_ne_deterministic {Q Symbol : Type*}
    (nba : NA.Buchi Q Symbol) (x : Symbol) (A : Set Q) :
    acceptingBreakpointComponentRule (Q := Q) (Symbol := Symbol) A ≠
      deterministicComponentRule := by
  intro heq
  let c : MComponent Q 1 :=
    { arity := 1
      sets := fun _ => ∅
      rank := fun _ => ⟨0, by omega⟩
      rank_injective := by intro a b _; exact Subsingleton.elim _ _
      disjoint := by intro a b _; simp }
  have hc : 1 + 0 + c.arity ≤ 2 := by simp [c]
  have ha := congrArg (fun rule : ComponentRule Q Symbol =>
    (rule.step nba c x 0 2 hc).arity) heq
  simp [acceptingBreakpointComponentRule, deterministicComponentRule, MComponent.step, c] at ha

/-- A tuple using the deterministic rule in an admissible family is responsible
for a deterministic region. -/
lemma AdmissibleRuleCases.detOnIn {Q Symbol : Type*}
    {nba : NA.Buchi Q Symbol} {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : AdmissibleRuleCases nba σ p) (x : Symbol)
    {i : Fin σ.m}
    (hrule : p.component.ruleOf i = deterministicComponentRule) :
    DeterministicOnIn nba (σ.prt i) := by
  rcases h.ruleCases i with hstd | ⟨hdet, hD⟩ | ⟨hbrk, _hacc⟩
  · exact (standardComponentRule_ne_deterministic (Q := Q) (Symbol := Symbol)
      nba x (hstd.symm.trans hrule)).elim
  · exact hD
  · exact (acceptingBreakpointComponentRule_ne_deterministic (Q := Q) (Symbol := Symbol)
      nba x (σ.prt i) (hbrk.symm.trans hrule)).elim

/-- SCC preservation gives full responsibility coverage. -/
lemma exists_mem_prt_of_scc (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (hSCC : SCCPreserving nba σ) (q : Q) :
    ∃ i : Fin σ.m, q ∈ σ.prt i := by
  obtain ⟨i, hi⟩ := hSCC (q : NbaSCC nba)
  exact ⟨i, hi q rfl⟩

/-- The store-carrier field of the obligations interface. -/
lemma carrier_eq_of_backgroundStore (σ : ModularSetup Q)
    {p : PluginFamily Q Symbol σ}
    (hstore : p.store = backgroundStoreRule (Set.univ : Set Q)) :
    ∀ st : Set Q, p.store.carrier st = st := by
  rw [hstore]
  intro st
  rfl

/-- Every family whose tuples satisfy the signal obligation has bounded
observable signals. -/
lemma signalsBoundedOfObligations [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : ∀ i : Fin σ.m, RuleObligations nba σ p i) :
    SignalsBounded p nba := by
  intro s x dec i r hr
  exact (h i).signal_bounded s x dec r hr

/-- Every family whose tuples satisfy the signal obligation has an
eventually-minimal event rank with the standard finite bound. -/
lemma existsMKFamEventOfObligations [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ∃ k : ℕ, k < 2 * σ.m * max 1 (Fintype.card Q) + σ.m + 2 ∧
      (∀ᶠ n in atTop,
        k ≤ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec) ∧
      (∃ᶠ n in atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec = k) :=
  runFam_exists_dominantRankFam_event p nba dec σs w (signalsBoundedOfObligations nba h)

/-- Generic terminal-transfer constructor: a tracked accepting run plus an
eventually minimal green rank yields `SoundnessConditionFam`. -/
lemma soundnessConditionFamOfEventGreen [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {u : ℕ → Q}
    (i : Fin σ.m) (N : ℕ)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in atTop, u n ∈ nba.accept)
    (htrack : ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps i).Qt)
    (k : ℕ)
    (hdom : ∀ᶠ n in atTop,
      k ≤ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec)
    (hhits : ∃ᶠ n in atTop,
      (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec = k)
    (hgreen : ∀ᶠ n in atTop,
      (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec = k →
      k ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec) :
    SoundnessConditionFam p nba dec σs w i N :=
  ⟨⟨u, hstart, hrun, hinf, htrack⟩, k, hdom, hhits, hgreen⟩

/-- A family with the thesis background store starts tracking exactly the NBA
start states. -/
lemma initFam_tracked_of_store (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (hstore : p.store = backgroundStoreRule (Set.univ : Set Q)) :
    (RawState.initFam p.store nba σ).Tracked = nba.start := by
  rw [hstore]
  exact RawState.initFam_tracked nba σ (Set.univ : Set Q)

/-- A relocated tuple satisfying the obligations stays inside its
responsibility set. -/
lemma relocCompFamQtSubsetPrtOfObligations (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (s : RawState Q σ) (x : Symbol) (j : Fin σ.m) :
    (s.relocCompFam p nba x j).Qt ⊆ σ.prt j :=
  (h j).reloc_Qt_subset_prt s x

/-- Every run tuple of a family satisfying the obligations stays inside its
responsibility set. -/
lemma runFamCompsQtSubsetPrtOfObligations [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m) :
    ∀ n, ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt ⊆ σ.prt j := by
  intro n
  induction n with
  | zero =>
    intro q hq
    simp only [RawState.runFam_zero, RawState.initFam, MComponent.Qt] at hq
    simp only [Set.mem_iUnion] at hq
    obtain ⟨a, ha⟩ := hq
    have ha' : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
    subst ha'
    simpa using ha.2
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact Set.Subset.trans
      (RawState.finalCompCFam_Qt_subset_relocCompFam p nba _ (w n) dec σs j)
      (relocCompFamQtSubsetPrtOfObligations nba h _ (w n) j)

/-- Every state of every NBA run is tracked by a family with the supplied
store facts. -/
lemma runFamTrackedOfFacts [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (hfacts : FamilyFacts nba σ p)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).Tracked := by
  intro n
  induction n with
  | zero =>
    rw [RawState.runFam_zero, hfacts.init_tracked]
    exact hstart
  | succ n ih =>
    exact hfacts.tracked_step dec σs w n ih (hrun n)

/-- An accepting run settling in one responsibility is either tracked by that
tuple or stored in the background, from the supplied obligations. -/
lemma runFamMemCompOrStoreOfObligations [Fintype Q]
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (hfacts : FamilyFacts nba σ p) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {u : ℕ → Q}
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (i : Fin σ.m) (N : ℕ) (hprt : ∀ n ≥ N, u n ∈ σ.prt i) :
    ∀ n ≥ N,
      u n ∈ ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps i).Qt ∨
      u n ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).store := by
  intro n hn
  have htr := runFamTrackedOfFacts nba hfacts dec σs w hstart hrun n
  rw [RawState.mem_tracked] at htr
  rcases htr with hst | ⟨j, hj⟩
  · exact Or.inr hst
  · left
    have hjprt := runFamCompsQtSubsetPrtOfObligations nba h dec σs w j n hj
    have hji : j = i := by
      by_contra hne
      exact (Set.disjoint_left.mp (σ.prt_disjoint j i hne) hjprt) (hprt n hn)
    subst hji
    exact hj

/-- A successor of a tracked tuple state stays in the stepped tuple under the
step-image obligation. -/
lemma stepCompFamQtOfMemCompOfObligations
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) {q q' : Q}
    (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') :
    q' ∈ (s.stepCompFam p nba x i).Qt := by
  rw [(h i).step_Qt s x]
  exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩

/-- A state released from the background store enters some tuple under the
release obligation. -/
lemma relocCompOfReleasedOfObligations (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : ∀ i : Fin σ.m, RuleObligations nba σ p i) (s : RawState Q σ) (x : Symbol)
    {q : Q} (hq : q ∈ ⋃ i, (s.relocCompStoreFam p nba x i).2.2) :
    ∃ j : Fin σ.m, q ∈ (s.relocCompFam p nba x j).Qt := by
  obtain ⟨i, _hi⟩ := Set.mem_iUnion.mp hq
  exact (h i).released_mem_reloc s x hq

/-- A stepped state already in its responsibility is kept by relocation under
the relocation obligation. -/
lemma relocCompOfMemStepOfMemPrtOfObligations
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (s : RawState Q σ) (x : Symbol) (j : Fin σ.m) {q' : Q}
    (hj : q' ∈ (s.stepCompFam p nba x j).Qt) (hprt : q' ∈ σ.prt j) :
    q' ∈ (s.relocCompFam p nba x j).Qt :=
  (h j).reloc_mem_of_mem_step_of_mem_prt s x hj hprt

/-- A newly relocated state of a family satisfying the obligations either
enters the tuple or is deferred to the background store. -/
lemma snewRelocOrStoreOfObligations (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : ∀ i : Fin σ.m, RuleObligations nba σ p i) (s : RawState Q σ) (x : Symbol)
    (j : Fin σ.m) {q : Q} (hnew : q ∈ s.SnewFam p nba x j) :
    q ∈ (s.relocCompFam p nba x j).Qt ∨
      q ∈ (s.relocStateFam p nba x).store :=
  (h j).new_mem_reloc_or_store s x hnew

/-- Every successor of a tracked state remains tracked by a background-store
family satisfying the obligations. -/
lemma trackedStepOfObligations [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (hSCC : SCCPreserving nba σ) (h : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (hstore : p.store = backgroundStoreRule (Set.univ : Set Q))
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (hq : q ∈ s.Tracked) (htr : nba.Tr q x q') :
    q' ∈ (s.finalStepFam p nba x dec σs).Tracked := by
  rw [RawState.mem_tracked] at hq ⊢
  rcases hq with hst | ⟨i, hi⟩
  · have hstepStore : q' ∈ s.stepStoreFam p nba x := by
      rw [RawState.stepStoreFam, RawState.stepStoreOf, hstore]
      simpa [backgroundStoreRule] using LTS.mem_setImage.mpr ⟨q, hst, htr⟩
    by_cases hrel : q' ∈ ⋃ i, (s.relocCompStoreFam p nba x i).2.2
    · obtain ⟨j, hj⟩ := relocCompOfReleasedOfObligations nba h s x hrel
      exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam p nba s x dec σs j hj⟩
    · exact Or.inl (by
        unfold RawState.finalStepFam RawState.relocStateFam
        rw [hstore]
        simp only [backgroundStoreRule]
        exact Or.inl ⟨hstepStore, hrel⟩)
  · have hstep : q' ∈ (s.stepCompFam p nba x i).Qt := by
      rw [(h i).step_Qt s x]
      exact LTS.mem_setImage.mpr ⟨q, hi, htr⟩
    by_cases hprt : q' ∈ σ.prt i
    · exact Or.inr ⟨i, RawState.relocCompFam_Qt_subset_finalCompCFam p nba s x dec σs i
        (relocCompOfMemStepOfMemPrtOfObligations nba h s x i hstep hprt)⟩
    · have hwall : q' ∈ s.WallFam p nba x := by
        rw [RawState.WallFam]
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, by
          rw [RawState.WiFam]
          exact ⟨hstep, hprt⟩⟩)
      obtain ⟨j, hjprt⟩ := exists_mem_prt_of_scc nba hSCC q'
      by_cases hstepj : q' ∈ (s.stepCompFam p nba x j).Qt
      · exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam p nba s x dec σs j
          (relocCompOfMemStepOfMemPrtOfObligations nba h s x j hstepj hjprt)⟩
      · have hnew : q' ∈ s.SnewFam p nba x j := by
          rw [RawState.SnewFam]
          exact ⟨⟨hwall, hjprt⟩, hstepj⟩
        rcases snewRelocOrStoreOfObligations nba h s x j hnew with hcomp | hst
        · exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam p nba s x dec σs j hcomp⟩
        · exact Or.inl (by simpa [RawState.finalStepFam, RawState.finalStepOf] using hst)

/-- A tracked successor that stays in its responsibility survives relocation
under the obligations. -/
lemma relocCompFamQtOfMemCompOfMemPrtOfObligations
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) {q q' : Q}
    (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt i) :
    q' ∈ (s.relocCompFam p nba x i).Qt := by
  have hstep : q' ∈ (s.stepCompFam p nba x i).Qt :=
    stepCompFamQtOfMemCompOfObligations nba h s x i hq htr
  exact (h i).reloc_mem_of_mem_step_of_mem_prt s x hstep hprt

/-- A tracked run that stays in one responsibility remains in that tuple for a
family satisfying the obligations. -/
lemma runFamMemCompOfMemPrtFromOfObligations [Fintype Q]
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (s0 : RawState Q σ) {u : ℕ → Q}
    (i : Fin σ.m) (N : ℕ)
    (hN : u N ∈ ((RawState.runFam p nba dec σs s0 w N).comps i).Qt)
    (hprt : ∀ n ≥ N, u n ∈ σ.prt i)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs s0 w n).comps i).Qt := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hN
  | succ m hm ih =>
    rw [show RawState.runFam p nba dec σs s0 w (m + 1)
        = (RawState.runFam p nba dec σs s0 w m).finalStepFam
            p nba (w m) dec σs from rfl]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    exact relocCompFamQtOfMemCompOfMemPrtOfObligations nba h _ (w m) i ih
      (hrun m) (hprt (m + 1) (by omega))

end LeanNbadet.Determinize
