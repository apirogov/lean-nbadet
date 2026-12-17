/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.Buchi
public import Cslib.Computability.Automata.Acceptors.OmegaAcceptor

/-!
# Deterministic parity automaton (DPA) — the construction's output model

First real module of `LeanNbadet`.
Defines the **transition-based** deterministic parity automaton with the
**min-even** acceptance convention, on top of Cslib's `DA`, and states the
calibration theorem "every deterministic Büchi automaton is a DPA".

The priority is **transition-based**: the determinization chapter emits
exactly one priority per macro-state/letter pair (det:445–448), whereas the
preliminaries colour *states* (prelim:467–470).  Repainting a state would
require choosing among incoming transitions, so the edge-based model is the
construction's natural output; min-even acceptance is unchanged.  The
representation choices and deviations are recorded in `THESIS_MAP.md` §6.

Style and notation follow Cslib (`Cslib.Computability.Automata`).
-/

@[expose] public section

open Cslib Automata Filter ωAcceptor

namespace LeanNbadet

variable {State Symbol : Type*}

/-- A deterministic parity automaton: a Cslib `DA` (a total deterministic
    transition function `tr` + a start state) plus a **priority on each
    transition**. A transition is identified by `(q, x)` because `DA` is
    deterministic. Convention (min-even): a run accepts iff the *minimum*
    priority occurring infinitely often is **even**. Priorities are in `ℕ`;
    no boundedness is assumed (see the acceptance clause below). -/
structure DPA (State Symbol : Type*) extends DA State Symbol where
  /-- Priority of the transition taken from state `q` on letter `x`. -/
  prio : State → Symbol → ℕ

namespace DPA

/-- The priority emitted at step `n` of the run of `a` on `xs` — i.e. the
    priority of the transition *taken* at step `n` (out of state `run xs n`). -/
def prioSeq (a : DPA State Symbol) (xs : ωSequence Symbol) (n : ℕ) : ℕ :=
  a.prio (a.run xs n) (xs n)

/-- **Min-even** acceptance, stated without assuming priorities are bounded:
    there is some even priority occurring infinitely often, and no smaller
    priority occurs infinitely often. Over `ℕ`'s well-ordering this is exactly
    "the minimum of the set of infinitely-occurring priorities is even". -/
@[simp]
instance : ωAcceptor (DPA State Symbol) Symbol where
  Accepts (a : DPA State Symbol) (xs : ωSequence Symbol) :=
    ∃ e : ℕ, Even e
      ∧ (∃ᶠ n in atTop, a.prioSeq xs n = e)
      ∧ ∀ p < e, ¬ ∃ᶠ n in atTop, a.prioSeq xs n = p

end DPA

/-! ## Calibration: every deterministic Büchi automaton is a DPA

Phase-0 warm-up, now proved. We colour each transition by its *source* state
(`0` if accepting, `1` otherwise). Then "min-i.o. priority is even" holds
exactly when accepting states are visited infinitely often — i.e. Büchi
acceptance. -/

namespace Calibration

open DA

-- For this warm-up we reason classically about membership in the (arbitrary)
-- accepting `Set State`. The real Phase-3 construction builds the priority from
-- finite macro-state data directly; its executable `Finset` mirror lives in
-- `Determinize/Exec/` and `LeanNbadetExec/`.
section
attribute [local instance] Classical.propDecidable

/-- Build a transition-based DPA from a deterministic Büchi automaton: colour
    each transition by its *source* state — `0` if the source is accepting,
    `1` otherwise. This directly mirrors the state-based parity colouring of
    the thesis (prelim:601–604) and keeps the calibration proof index-free. -/
noncomputable def dbaToDpa (dba : DA.Buchi State Symbol) : DPA State Symbol where
  toDA := dba.toDA
  prio := fun q _ => if q ∈ dba.accept then 0 else 1

/-- The per-step priority of `dbaToDpa` is `0` exactly when the current run
    state is accepting. -/
lemma prioSeq_eq_zero_iff (dba : DA.Buchi State Symbol) (xs : ωSequence Symbol)
    (n : ℕ) :
    (dbaToDpa dba).prioSeq xs n = 0 ↔ dba.run xs n ∈ dba.accept := by
  change (if dba.run xs n ∈ dba.accept then (0:ℕ) else 1) = 0
       ↔ dba.run xs n ∈ dba.accept
  split <;> simp_all

/-- The DPA built by `dbaToDpa` recognises exactly the same ω-language as the
    original DBA (prelim:601–604).  (Closes the former `buchi_eq_parity`
    placeholder.) -/
theorem dba_to_dpa_language (dba : DA.Buchi State Symbol) :
    ωAcceptor.language dba = ωAcceptor.language (dbaToDpa dba) := by
  ext xs
  -- Both `language`s reduce definitionally to their `Accepts` predicates.
  change (∃ᶠ k in atTop, dba.run xs k ∈ dba.accept) ↔
       (∃ e, Even e ∧ (∃ᶠ n in atTop, (dbaToDpa dba).prioSeq xs n = e)
                   ∧ ∀ p < e, ¬ ∃ᶠ n in atTop, (dbaToDpa dba).prioSeq xs n = p)
  have hprio := prioSeq_eq_zero_iff dba xs   -- prioSeq n = 0  ↔  run n ∈ accept
  constructor
  · -- Büchi ⇒ DPA, witnessed by the even priority 0.
    intro h
    refine ⟨0, ⟨0, rfl⟩, ?_, ?_⟩
    · simpa only [hprio] using h
    · intro p hp; omega              -- no `p < 0` in ℕ
  · -- DPA ⇒ Büchi.
    rintro ⟨e, he, hfreq, hmin⟩
    obtain ⟨k, hk⟩ := he             -- `Even e`  ⇒  e = 2*k
    obtain ⟨n, hn⟩ := hfreq.exists
    have heq : (dbaToDpa dba).prioSeq xs n
               = if dba.run xs n ∈ dba.accept then (0:ℕ) else 1 := rfl
    rw [heq] at hn
    -- only priorities 0 and 1 are ever emitted, and `e` is even ⇒ `e = 0`.
    have h01 : e = 0 ∨ e = 1 := by
      by_cases hacc : dba.run xs n ∈ dba.accept
      · simp [hacc] at hn; left; omega
      · simp [hacc] at hn; right; omega
    have he0 : e = 0 := by rcases h01 with rfl | rfl <;> omega
    subst he0
    simpa only [hprio] using hfreq

end
end Calibration

end LeanNbadet
