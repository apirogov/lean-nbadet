/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa

/-!
# The tail interface (M5 Layer 2, opt:252–273)

The correctness theorem of the modular construction
(`optimizations.tex` theorem p.273) decomposes into four obligations that all
speak about the *tail* of a run, once the run has settled into a single
tuple.  This module states that interface and proves the capstone
`modular_complete` from it, so that filling in the four obligations (Layer 3,
plus the per-instance `SCCPreserving` of Layer 4) does not change the
capstone.

The four obligations:

* soundness analysis (`Accepts nba w → ∃ i N, TailSound …`): an accepting NBA
  run eventually stays in one tuple `i` (Layer 1: `mRun_final_tuple`) and the
  global dominating rank becomes eventually always green (Layer 3);
* soundness transfer (`TailSound … → Accepts (mDPA …) w`): eventual-always
  green dominating rank ⟹ the emitted priorities are eventually even, hence
  the min-i.o. priority is even (Layer 3, needs the priority bound);
* completeness analysis (`Accepts (mDPA …) w → ∃ i j r, TailComplete …`): the
  even min-i.o. priority `2r` is emitted by the green rank `r`, which is
  carried by one tuple `i` from some time `j` on (Layer 3, rank stabilization);
* completeness transfer (`TailComplete … → Accepts nba w`): the tuple `i`
  whose tracked sets realize the rank `r` forever contains an accepting NBA
  run (Layer 3, König extraction).

Thesis references: `opt:NNN` = `optimizations.tex`, `det:NNN` =
`determinization.tex`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

namespace MacroState

variable [Fintype Q]

/-- **Parity of the modular priority** (opt:241–244, the acceptance-relevant
    statement): the priority is even exactly when the global dominating rank
    `k` is green. -/
lemma mPrio_even_iff (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    Even (mPrio nba s x dec) ↔ mK nba s x dec ∈ mGreen nba s x dec := by
  unfold mPrio
  dsimp only
  by_cases hg : mK nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]
    exact ⟨fun _ => hg, fun _ => ⟨mK nba s x dec, by omega⟩⟩
  · rw [ite_eq_right hg]
    refine ⟨fun he => absurd he ?_, fun h => absurd h hg⟩
    obtain ⟨m, hm⟩ := he
    have hge : 1 ≤ max 1 (mK nba s x dec) := Nat.le_max_left 1 _
    omega

/-- The modular priority when `k` is green: `2k`. -/
lemma mPrio_eq_of_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : mK nba s x dec ∈ mGreen nba s x dec) :
    mPrio nba s x dec = 2 * mK nba s x dec := by
  unfold mPrio
  dsimp only
  rw [ite_eq_left h]

/-- The modular priority when `k` is not green: `2·max 1 k − 1` (odd). -/
lemma mPrio_eq_of_not_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : mK nba s x dec ∉ mGreen nba s x dec) :
    mPrio nba s x dec = 2 * max 1 (mK nba s x dec) - 1 := by
  unfold mPrio
  dsimp only
  rw [ite_eq_right h]

end MacroState

open MacroState

/-- **Soundness tail condition**: some accepting NBA run stays in tuple `i`
    from time `N` on, and the global dominating rank of the modular run is
    eventually always green. -/
def TailSound (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (N : ℕ) : Prop :=
  ∃ u : ℕ → Q,
    (u 0 ∈ nba.start) ∧
    (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
    (∃ᶠ n in atTop, u n ∈ nba.accept) ∧
    (∀ n ≥ N, u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt) ∧
    ∃ L, ∀ n ≥ L, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
      ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec

/-- **Completeness tail condition**: from time `j` on, the even priority `2r`
    is emitted and everything smaller only finitely often, and the green rank
    `r` is carried by tuple `i` (its per-tuple prune signal). -/
def TailComplete (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (j r : ℕ) : Prop :=
  (∀ n ≥ j, r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green) ∧
  (∃ᶠ n in atTop, mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r) ∧
  (∀ p < 2 * r, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p)

/-- **The capstone** (M5, thesis theorem p.273): the modular DPA accepts
    exactly the NBA's words, *given* the four Layer-3 obligations
    (`hSoundAnalysis`, `hSoundTransfer`, `hCompleteAnalysis`,
    `hCompleteTransfer`). -/
theorem modular_complete (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hSoundAnalysis : ωAcceptor.Accepts nba w → ∃ i : Fin σ.m, ∃ N : ℕ,
      TailSound nba σ dec σs w i N)
    (hSoundTransfer : ∀ (i : Fin σ.m) (N : ℕ), TailSound nba σ dec σs w i N →
      ωAcceptor.Accepts (mDPA nba σ dec σs) w)
    (hCompleteAnalysis : ωAcceptor.Accepts (mDPA nba σ dec σs) w →
      ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      TailComplete nba σ dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔ ωAcceptor.Accepts nba w := by
  constructor
  · intro hacc
    obtain ⟨i, j, r, hT⟩ := hCompleteAnalysis hacc
    exact hCompleteTransfer i j r hT
  · intro hacc
    obtain ⟨i, N, hS⟩ := hSoundAnalysis hacc
    exact hSoundTransfer i N hS

end LeanNbadet.Determinize
