/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# The SCC frame (M5 Layer 1, opt:416–617)

The terminal-transfer argument of the modular construction's correctness proof
works on the strongly connected components (SCCs) of the NBA: once a run
enters an SCC it either stays there or moves to a strictly later SCC of the
condensation, and a run's SCC sequence is therefore eventually constant
(finitely many components).  `SCCPreserving` (introduced here) says that the
responsibility sets `prt i` of the modular setup respect the SCC partition;
it is the only per-instance obligation of the framework.

Mathlib provides the SCCs via `Quiver.StronglyConnectedComponent`; the NBA is
viewed as the quiver with arrows the labeled transitions (`{x // nba.Tr a x b}`).
The eventual-constancy argument only needs that the SCCs occurring in a run
form a subset of the image of the finite vertex set (`Set.Finite`), not a
`Finset`; for the concrete `sccSetup` instance we additionally derive a
`Fintype` from `Finite` (noncomputably, via the surjective SCC map).

Thesis references: `opt` = `optimizations.tex` (§2, thm:inclusions and the
SCC/breakpoint construction), `det:NNN` = `determinization.tex`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The NBA viewed as a quiver: an arrow `a ⟶ b` is a labeled transition
    `a --x--> b`. -/
@[instance_reducible]
def nbaQuiver (nba : NA.Buchi Q Symbol) : Quiver Q :=
  ⟨fun a b => {x : Symbol // nba.Tr a x b}⟩

/-- The SCCs of the NBA (the `Quiver.StronglyConnectedComponent`s of
    `nbaQuiver`). -/
abbrev NbaSCC (nba : NA.Buchi Q Symbol) : Type _ :=
  @Quiver.StronglyConnectedComponent Q (nbaQuiver nba)

/-- The SCCs of a finite NBA form a finite type (the SCC map is surjective). -/
instance nbaSCCFinite [Finite Q] (nba : NA.Buchi Q Symbol) : Finite (NbaSCC nba) :=
  Finite.of_surjective (fun q : Q => (q : NbaSCC nba))
    (fun c => Quotient.inductionOn c (fun q => ⟨q, rfl⟩))

/-- The SCCs of a finite NBA form a `Fintype` (noncomputably, via `Finite`). -/
noncomputable instance nbaSCCFintype [Finite Q] (nba : NA.Buchi Q Symbol) :
    Fintype (NbaSCC nba) :=
  Fintype.ofFinite _

/-- **The SCC sequence of any run is eventually constant.**  Along a path, once
    the strongly connected component changes it can never be revisited (returning
    would merge the two components); the components occurring in a run are
    contained in the image of the finite vertex set, so only finitely many
    changes are possible. -/
theorem scc_eventually_constant {V : Type*} [Finite V] [instQ : Quiver V] (u : ℕ → V)
    (hstep : ∀ n, Nonempty (Quiver.Hom (u n) (u (n + 1)))) :
    ∃ N, ∀ n ≥ N, (u n : Quiver.StronglyConnectedComponent V) =
      (u N : Quiver.StronglyConnectedComponent V) := by
  let f : ℕ → Quiver.StronglyConnectedComponent V :=
    fun n => (u n : Quiver.StronglyConnectedComponent V)
  have hpath : ∀ {a b : ℕ}, a ≤ b → Nonempty (Quiver.Path (u a) (u b)) := by
    intro a b hab
    exact Nat.le_induction (P := fun b _ => Nonempty (Quiver.Path (u a) (u b)))
      ⟨Quiver.Path.nil⟩ (fun b _ ih => by
        obtain ⟨p⟩ := ih
        obtain ⟨e⟩ := hstep b
        exact ⟨p.cons e⟩) b hab
  have hconst : ∀ {n m : ℕ}, n ≤ m → f n = f m →
      ∀ k, n ≤ k → k ≤ m → f k = f n := by
    intro n m _ heq k hnk hkm
    obtain ⟨p1⟩ := hpath hnk
    obtain ⟨p2⟩ := hpath hkm
    have hback : Nonempty (Quiver.Path (u m) (u n)) :=
      ((Quiver.StronglyConnectedComponent.eq (u m) (u n)).1 heq.symm).1
    refine (Quiver.StronglyConnectedComponent.eq (u k) (u n)).2 ⟨?_, ⟨p1⟩⟩
    exact ⟨p2.comp hback.some⟩
  by_contra hnot
  push Not at hnot
  choose g hg using hnot
  let nseq : ℕ → ℕ := fun j => Nat.rec 0 (fun _ p => g p) j
  have hnseq_mono : Monotone nseq := by
    apply monotone_nat_of_le_succ
    intro j
    change nseq j ≤ g (nseq j)
    exact (hg (nseq j)).1
  have hne : ∀ j, f (nseq (j + 1)) ≠ f (nseq j) := fun j => (hg (nseq j)).2
  have hpair : ∀ {i j : ℕ}, i < j → f (nseq i) ≠ f (nseq j) := by
    intro i j hij heq
    have hle : nseq i ≤ nseq j := hnseq_mono (Nat.le_of_lt hij)
    have hle1 : nseq i ≤ nseq (i + 1) := hnseq_mono (Nat.le_succ i)
    have hle2 : nseq (i + 1) ≤ nseq j := hnseq_mono hij
    exact hne i (hconst hle heq (nseq (i + 1)) hle1 hle2)
  have hinj : Function.Injective fun j => f (nseq j) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hpair h)
    · exact h
    · exact absurd hij.symm (hpair h)
  have hinf : (Set.range fun j => f (nseq j)).Infinite :=
    Set.infinite_range_of_injective hinj
  have hfin : (Set.range f).Finite := by
    refine ((Set.finite_univ (α := V)).image (fun q : V =>
      (q : Quiver.StronglyConnectedComponent V))).subset ?_
    rintro c ⟨n, rfl⟩
    exact ⟨u n, trivial, rfl⟩
  refine hinf (hfin.subset ?_)
  rintro c ⟨j, rfl⟩
  exact ⟨nseq j, rfl⟩

/-- `scc_eventually_constant` in the NBA formulation: every NBA run's SCC
    sequence is eventually constant. -/
theorem nba_scc_eventually_constant [Finite Q] (nba : NA.Buchi Q Symbol) (u : ℕ → Q)
    (hstep : ∀ n, ∃ x : Symbol, nba.Tr (u n) x (u (n + 1))) :
    ∃ N, ∀ n ≥ N, (u n : NbaSCC nba) = (u N : NbaSCC nba) :=
  scc_eventually_constant (instQ := nbaQuiver nba) u fun n =>
    (hstep n).elim fun x hx => ⟨⟨x, hx⟩⟩

/-- **SCC preservation** (the per-instance obligation of the framework): every
    strongly connected component of the NBA is contained in a single
    responsibility set `prt i`.

    This quantifies over *all* SCCs, including unreachable ones, so it is
    stronger than the run-level obligation, which only needs the SCCs visited
    by the accepting run. -/
def SCCPreserving (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) : Prop :=
  ∀ c : NbaSCC nba, ∃ i : Fin σ.m, ∀ q : Q, (q : NbaSCC nba) = c → q ∈ σ.prt i

/-- The **SCC-partition modular setup**: one tuple per strongly connected
    component of the NBA, with `prt i` the states of the `i`-th component.
    This is the canonical concrete instance of the framework's per-instance
    obligation (`SCCPreserving`). -/
noncomputable def sccSetup (nba : NA.Buchi Q Symbol) [Finite Q] : ModularSetup Q where
  m := Fintype.card (NbaSCC nba)
  prt := fun i => {q | (q : NbaSCC nba) = (Fintype.equivFin (NbaSCC nba)).symm i}
  prt_disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    simp only [Set.mem_ofPred_eq] at hqi hqj
    exact hij ((Fintype.equivFin (NbaSCC nba)).symm.injective (by rw [← hqi, ← hqj]))

/-- The SCC-partition setup satisfies its per-instance obligation
    `SCCPreserving`. -/
theorem sccSetup_sccPreserving (nba : NA.Buchi Q Symbol) [Finite Q] :
    SCCPreserving nba (sccSetup nba) := by
  intro c
  refine ⟨Fintype.equivFin (NbaSCC nba) c, ?_⟩
  intro q hq
  simp only [sccSetup, Set.mem_ofPred_eq]
  rw [hq]
  exact (Equiv.symm_apply_apply _ _).symm

/-- With SCC preservation, a run eventually lies in a single responsibility set
    (the responsibility part of `run_final_tuple`; the tuple-`Qt` containment
    additionally needs the run-tracking invariant). -/
lemma eventually_mem_prt_of_scc [Finite Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (hSCC : SCCPreserving nba σ) (u : ℕ → Q)
    (hstep : ∀ n, ∃ x : Symbol, nba.Tr (u n) x (u (n + 1))) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N, u n ∈ σ.prt i := by
  obtain ⟨N, hN⟩ := nba_scc_eventually_constant nba u hstep
  obtain ⟨i, hi⟩ := hSCC (u N : NbaSCC nba)
  exact ⟨N, i, fun n hn => hi (u n) (hN n hn)⟩

/-- **Run tracking (Layer 1):** every state of an NBA run is tracked by the
    modular run (buffer or some component), and if it belongs to a
    responsibility `prt j` it is tracked by tuple `j`. -/
theorem mRun_tracks (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {u : ℕ → Q} {w : ωSequence Symbol} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    (∀ n, u n ∈ (MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).Qs) ∧
    (∀ n (j : Fin σ.m), u n ∈ σ.prt j →
      u n ∈ ((MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).comps j).Qt) := by
  have hP : ∀ n, u n ∈
      (MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).Qs ∧
      ∀ j : Fin σ.m, u n ∈ σ.prt j →
        u n ∈ ((MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).comps j).Qt := by
    intro n
    induction n with
    | zero =>
      constructor
      · by_cases hU : ∃ j : Fin σ.m, u 0 ∈ σ.prt j
        · obtain ⟨j, hj⟩ := hU
          right
          exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨(0 : Fin 1), ⟨hstart, hj⟩⟩⟩
        · left
          exact ⟨hstart, fun hmem => hU (Set.mem_iUnion.mp hmem)⟩
      · intro j hj
        exact Set.mem_iUnion.mpr ⟨(0 : Fin 1), ⟨hstart, hj⟩⟩
    | succ n ih =>
      have htracks := MacroState.mTransition_tracks nba
        (MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n) (w n) dec σs ih.1 (hrun n)
      constructor
      · by_cases hU : ∃ j : Fin σ.m, u (n + 1) ∈ σ.prt j
        · obtain ⟨j, hj⟩ := hU
          right
          exact Set.mem_iUnion.mpr ⟨j, htracks.1 j hj⟩
        · left
          exact htracks.2 (fun hmem => hU (Set.mem_iUnion.mp hmem))
      · intro j hj
        simpa only [MacroState.mRun_succ] using htracks.1 j hj
  exact ⟨fun n => (hP n).1, fun n j hj => (hP n).2 j hj⟩

/-- **The final tuple (Layer 1):** under SCC preservation, an NBA run
    eventually stays inside one tuple's tracked set `Qt`. -/
theorem mRun_final_tuple (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hSCC : SCCPreserving nba σ) {u : ℕ → Q} {w : ωSequence Symbol}
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N,
      u n ∈ ((MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).comps i).Qt := by
  obtain ⟨N, i, hN⟩ := eventually_mem_prt_of_scc nba σ hSCC u fun n => ⟨w n, hrun n⟩
  exact ⟨N, i, fun n hn => (mRun_tracks nba σ σs dec hstart hrun).2 n i (hN n hn)⟩

/-- **The final responsibility part (Layer 1):** under SCC preservation, an NBA
    run is eventually contained in one responsibility set `prt i`.  This is the
    eventual `hprt` form of `mRun_final_tuple`. -/
theorem mRun_final_prt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Finite Q]
    (hSCC : SCCPreserving nba σ) {u : ℕ → Q} {w : ωSequence Symbol}
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N, u n ∈ σ.prt i :=
  eventually_mem_prt_of_scc nba σ hSCC u fun n => ⟨w n, hrun n⟩

/-- **A non-empty path starts with an edge.** -/
theorem path_exists_hom_of_length_ne_zero {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (h : p.length ≠ 0) :
    ∃ c : V, Nonempty (Quiver.Hom a c) ∧ Nonempty (Quiver.Path c b) := by
  revert h
  induction p with
  | nil => intro h; exact absurd rfl h
  | cons p e ih =>
    intro h
    by_cases hp : p.length = 0
    · cases p with
      | nil => exact ⟨_, ⟨e⟩, ⟨Quiver.Path.nil⟩⟩
      | cons _ _ => simp only [Quiver.Path.length_cons] at hp; omega
    · obtain ⟨d, hd, hpath⟩ := ih hp
      exact ⟨d, hd, ⟨hpath.some.cons e⟩⟩

/-- **A state in a non-trivial strongly connected component has an outgoing edge
    staying in the component.**  If `u ≠ v` are in the same SCC, the paths
    `u →* v` and `v →* u` make `u` lie on a cycle; splitting the first path at
    its first edge gives a successor `w` that reaches back to `u`. -/
theorem exists_hom_same_scc_of_ne {V : Type*} [Quiver V] {u v : V}
    (h : (u : Quiver.StronglyConnectedComponent V)
      = (v : Quiver.StronglyConnectedComponent V)) (hne : u ≠ v) :
    ∃ w : V, Nonempty (Quiver.Hom u w) ∧
      (w : Quiver.StronglyConnectedComponent V) =
        (u : Quiver.StronglyConnectedComponent V) := by
  obtain ⟨hu, hv⟩ := (Quiver.StronglyConnectedComponent.eq u v).1 h
  obtain ⟨p⟩ := hu
  have hlen : p.length ≠ 0 := by
    intro hp
    cases p with
    | nil => exact hne rfl
    | cons _ _ => simp only [Quiver.Path.length_cons] at hp; omega
  obtain ⟨w, hedge, hpath⟩ := path_exists_hom_of_length_ne_zero p hlen
  refine ⟨w, hedge, ?_⟩
  exact (Quiver.StronglyConnectedComponent.eq w u).2
    ⟨⟨hpath.some.comp hv.some⟩, ⟨Quiver.Hom.toPath hedge.some⟩⟩

end LeanNbadet.Determinize
