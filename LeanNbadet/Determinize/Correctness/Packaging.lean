/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Exec
public import LeanNbadet.Determinize.Correctness.ExecCorr
public import LeanNbadet.Determinize.Correctness.Soundness

/-!
# The executable DPA is language-correct

This module is the soundness capstone.  The lower executable-correspondence
layer (`startSlice`, `initialMacroState`, `htrans_of_total`, `dpRun_corr_G`,
`prioSeq_eq_pipeline`) lives in `Correctness/ExecCorr.lean`; this module adds
the abstract σ-suite (`Soundness.lean`) and the accept/language capstones.

* The **executable** mirror (`Exec.lean`): `determinizeE`, with
  `determinize_spec` relating each of its steps to the abstract pipeline.
* The **abstract** σ-suite (`Soundness.lean`): `nba_to_dpaσ`, which
  produces an even priority occurring i.o. on the construction sequence.

Thesis: soundness is `lem:nba_to_dpa` (det:1424); the overall statement is
`thm:det_correctness` (det:1308–1313); the strategy emulations are
`prp:emulate-safra` (det:1289–1294).
-/

@[expose] public section

open Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Packaging

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **The language level: `determinizeG` accepts the NBA's language**
    (lem:nba_to_dpa, det:1424) for any compatible strategy pair.  The generic
    mirror of `determinizeE_accepts`. -/
theorem determinizeG_accepts [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q) (hσ : StrategyCorr σs σsAbs)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)) w := by
  have hne : nba.start.Nonempty :=
    ⟨acceptingRun nba w haccept 0, acceptingRun_start nba w haccept⟩
  obtain ⟨m, hio, heven, hno⟩ :=
    nba_to_dpaσ nba σsAbs w haccept (initialMacroState nba hne)
      (initialMacroState_hinit nba hne (acceptingRun_start nba w haccept))
      (htrans_of_total nba htotal w)
  have hprio := prioSeq_eq_pipeline_G nba σs σsAbs hσ htotal hne w
  refine ⟨m, heven, ?_, ?_⟩
  · rw [Filter.frequently_atTop]
    intro j
    obtain ⟨i, hi, hpi⟩ := hio j
    exact ⟨i, hi, by rw [hprio i]; exact hpi⟩
  · intro p hp hfreq
    obtain ⟨i₀, hi₀⟩ := hno p hp
    obtain ⟨i, hi, hpi⟩ := (Filter.frequently_atTop.mp hfreq) i₀
    exact hi₀ i hi (by rw [← hprio i]; exact hpi)

/-- **Executable Safra determinization accepts the NBA's language.** -/
theorem determinizeSafra_accepts [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts
      (determinizeG nba (safraEMergeStrategy Q) (startSlice nba) (startSlice_rank_lt nba)) w :=
  determinizeG_accepts nba (safraEMergeStrategy Q) (safraStrategy Q)
    strategyCorr_safra htotal w haccept

/-- **Executable max-collapse determinization accepts the NBA's language.** -/
theorem determinizeMaxCollapse_accepts [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts
      (determinizeG nba (maxCollapseEMergeStrategy (Q := Q)) (startSlice nba)
        (startSlice_rank_lt nba)) w :=
  determinizeG_accepts nba (maxCollapseEMergeStrategy (Q := Q)) (maxCollapseStrategy Q)
    strategyCorr_maxCollapse htotal w haccept

/-! ## The identity specialization

The generic block above is the primary development.  The identity instances
(`determinizeE`, `strategyCorr_identity`) are specializations, not parallel
proofs: `determinizeG_identity` (Exec.lean) identifies
`determinizeG nba identityEMergeStrategy` with `determinizeE`. -/

/-- **The run-state correspondence** (`dpRun_corr_G` at the identity pair). -/
lemma dpRun_corr [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length)
    (ms0 : MacroStateAt Q)
    (hp0 : ms0.poolSize = startSlice.length)
    (hc0 : ComponentCorr ms0.comp (componentOfE startSlice hstart))
    (w : Cslib.ωSequence Symbol) :
    ∀ n,
      ((macroStateSeqσ nba (identityMergeStrategy Q) ms0 w
        (htrans_of_total nba htotal w)) n).poolSize
        = ((determinizeE nba startSlice hstart).run' w n).1.length
      ∧ ComponentCorr
          ((macroStateSeqσ nba (identityMergeStrategy Q) ms0 w
            (htrans_of_total nba htotal w)) n).comp
          (componentOfE ((determinizeE nba startSlice hstart).run' w n).1
            ((determinizeE nba startSlice hstart).run' w n).2) := by
  have h := dpRun_corr_G nba (identityEMergeStrategy (Q := Q)) (identityMergeStrategy Q)
    strategyCorr_identity htotal startSlice hstart ms0 hp0 hc0 w
  have hrun : ∀ n, (determinizeG nba (identityEMergeStrategy (Q := Q)) startSlice hstart).run' w n
      = (determinizeE nba startSlice hstart).run' w n := fun n =>
    congrArg (fun a => a.run' w n) (determinizeG_identity nba startSlice hstart)
  intro n
  have hn := h n
  rw [hrun n] at hn
  exact hn

/-- **The executable DPA's runs stay in a finite slice space:** every state
    reached along a run from the canonical start has slice length at most
    `|Q|` (the states are valid components after the first step, and the
    initial slice has length one).  Consequently all run states lie in the
    finite set of slices of length `≤ |Q|` with ranks in range. -/
theorem determinizeE_run_length_le [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) :
    ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n).1.length
      ≤ Fintype.card Q := by
  have hcorr := dpRun_corr nba htotal (startSlice nba) (startSlice_rank_lt nba)
    (initialMacroState nba hne) (initialMacroState_poolSize nba hne)
    (initialMacroState_corr nba hne) w
  rcases n with _ | m
  · have hcard : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
    change ((startSlice nba).length) ≤ Fintype.card Q
    simp only [startSlice, List.length_cons, List.length_nil]
    omega
  · rw [← (hcorr (m + 1)).1]
    rw [← macroStateSeqσ_poolSize_eq_arity nba (identityMergeStrategy Q)
      (initialMacroState nba hne) w (htrans_of_total nba htotal w) (m + 1) (by omega)]
    exact Component.arity_le_card _


/-! ## Totalization (the degenerate-NBA wrapper)

A fresh non-accepting sink `none` loops on every letter; a state with no
successor on the letter moves to the sink.  The language is unchanged, and
every state has a successor. -/

/-- The totalized NBA over `Option Q`. -/
noncomputable def totalize (nba : NA.Buchi Q Symbol) : NA.Buchi (Option Q) Symbol where
  Tr a x b := match a, b with
    | some q, some q' => nba.Tr q x q'
    | some q, none => ∀ q', ¬ nba.Tr q x q'
    | none, none => True
    | none, some _ => False
  start := some '' nba.start
  accept := some '' nba.accept

/-- The totalized NBA is total. -/
theorem totalize_total (nba : NA.Buchi Q Symbol) :
    ∀ (a : Option Q) (x : Symbol), ∃ b, (totalize nba).Tr a x b := by
  intro a x
  match a with
  | none => exact ⟨none, trivial⟩
  | some q =>
    by_cases h : ∃ q', nba.Tr q x q'
    · obtain ⟨q', hq'⟩ := h
      exact ⟨some q', hq'⟩
    · exact ⟨none, fun q' hq' => h ⟨q', hq'⟩⟩

/-- The totalized start is nonempty iff the original one is. -/
theorem totalize_start_nonempty (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty) :
    (totalize nba).start.Nonempty := by
  obtain ⟨q, hq⟩ := hne
  exact ⟨some q, q, hq, rfl⟩

/-- **Totalization preserves the language.** -/
theorem totalize_accepts_iff (nba : NA.Buchi Q Symbol) (w : Cslib.ωSequence Symbol) :
    ωAcceptor.Accepts (totalize nba) w ↔ ωAcceptor.Accepts nba w := by
  constructor
  · rintro ⟨ss, hrun, hacc⟩
    have hnotmem : none ∉ (totalize nba).accept := by
      rintro ⟨q, -, heq⟩
      cases heq
    -- the sink is absorbing
    have habs : ∀ k, ss k = none → ∀ m ≥ k, ss m = none := by
      intro k hk m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction d with
      | zero => simpa using hk
      | succ d ih =>
        have ht := hrun.trans (k + d)
        rw [ih] at ht
        cases hnext : ss (k + d + 1) with
        | none => rfl
        | some q' =>
          rw [hnext] at ht
          exact absurd ht (by simp [totalize])
    have hsome : ∀ k, ∃ q, ss k = some q := by
      intro k
      cases hk : ss k with
      | some q => exact ⟨q, rfl⟩
      | none =>
        exfalso
        obtain ⟨n, hn_acc, hn_ge⟩ :=
          (hacc.and_eventually (Filter.eventually_atTop.mpr ⟨k, fun n hn => hn⟩)).exists
        rw [habs k hk n hn_ge] at hn_acc
        exact hnotmem hn_acc
    let qs : ℕ → Q := fun n => (hsome n).choose
    have hqs : ∀ n, ss n = some (qs n) := fun n => (hsome n).choose_spec
    refine ⟨qs, ⟨?_, ?_⟩, ?_⟩
    · have hs0 := hrun.start
      rw [hqs 0] at hs0
      obtain ⟨q0, hq0, heq⟩ := hs0
      obtain rfl := Option.some.inj heq
      exact hq0
    · intro n
      have ht := hrun.trans n
      rw [hqs n, hqs (n + 1)] at ht
      exact ht
    · refine hacc.mono ?_
      intro n hn
      rw [hqs n] at hn
      obtain ⟨q, hq, heq⟩ := hn
      obtain rfl := Option.some.inj heq
      exact hq
  · rintro ⟨ss, hrun, hacc⟩
    refine ⟨fun n => some (ss n), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨ss 0, hrun.start, rfl⟩
    · intro n
      exact hrun.trans n
    · refine hacc.mono ?_
      intro n hn
      exact ⟨ss n, hn, rfl⟩

/-- The one-state DPA with the constant odd priority `1` accepts nothing. -/
def emptyDPA (Symbol : Type*) : DPA PUnit Symbol where
  tr _ _ := ⟨⟩
  start := ⟨⟩
  prio _ _ := 1

/-- The empty DPA accepts nothing. -/
theorem emptyDPA_accepts_false (Symbol : Type*) (w : Cslib.ωSequence Symbol) :
    ¬ ωAcceptor.Accepts (emptyDPA Symbol) w := by
  rintro ⟨e, heven, hfreq, -⟩
  have h1 : (1 : ℕ) ≠ e := by
    rintro rfl
    obtain ⟨k, hk⟩ := heven
    omega
  have hconst : (emptyDPA Symbol).prioSeq w = fun _ => 1 := by
    funext n
    rfl
  rw [hconst] at hfreq
  exact h1 (Filter.Frequently.exists hfreq).choose_spec


/-- **Every state of an executable run is a valid slice:** the run corresponds
    to the abstract component sequence (`dpRun_corr`), whose sets are nonempty
    and pairwise disjoint, and `ComponentCorr` transfers both properties. -/
lemma run_sliceValid [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) :
    SliceValid ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n).1 := by
  have hc := (dpRun_corr nba htotal (startSlice nba) (startSlice_rank_lt nba)
    (initialMacroState nba hne) (initialMacroState_poolSize nba hne)
    (initialMacroState_corr nba hne) w n).2
  constructor
  · intro i
    have h1 := ((macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
      w (htrans_of_total nba htotal w)) n).comp.nonempty
      (⟨i.1, by rw [hc.arity_eq]; exact i.isLt⟩ : Fin _)
    have h2 := hc.sets_eq i.1 (by rw [hc.arity_eq]; exact i.isLt) i.isLt
    rw [← h2] at h1
    exact Finset.coe_nonempty.mp h1
  · refine List.pairwise_iff_getElem.mpr ?_
    intro i j hi hj hij
    have h1 := ((macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
      w (htrans_of_total nba htotal w)) n).comp.disjoint
      (⟨i, by rw [hc.arity_eq]; exact hi⟩ : Fin _)
      (⟨j, by rw [hc.arity_eq]; exact hj⟩ : Fin _) (by
        intro heq
        exact hij.ne (by simpa using congrArg Fin.val heq))
    have h2 := hc.sets_eq i (by rw [hc.arity_eq]; exact hi) hi
    have h3 := hc.sets_eq j (by rw [hc.arity_eq]; exact hj) hj
    rw [← h2, ← h3] at h1
    exact Finset.disjoint_coe.mp h1

/-- **The executable identity DPA accepts the NBA's language**
    (`determinizeG_accepts` at the identity pair). -/
theorem determinizeE_accepts [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)) w := by
  have h := determinizeG_accepts nba (identityEMergeStrategy (Q := Q)) (identityMergeStrategy Q)
    strategyCorr_identity htotal w haccept
  rw [determinizeG_identity nba (startSlice nba) (startSlice_rank_lt nba)] at h
  exact h

end LeanNbadet.Determinize.Packaging
