/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ExtReloc
public import LeanNbadet.Determinize.PruneZero

/-!
# Run-level simulation between the active and the extended setup

The rejecting plugin uses two modular setups on the same state space `Q`:

* `activeSCCSetup nba` — one tuple per non-rejecting SCC, the rejecting states
  sitting in the buffer;
* `extSetup nba` — the same active tuples first, plus a single final tuple
  responsible for *all* rejecting states (`PluginChecks`).

`extMapState` embeds an active macro-state into the extended one, and
`ExtReloc` proves that the relocated pre-slice of an embedded active tuple has
the same rank-`0` coding in both setups.  The present file turns this
one-state comparison into a **run-level simulation** and uses it to transfer
the `hzero_red` obligation (`Settled`, `Correctness`) from the extended setup
to the active one.

## Contents

* `ExtSim` — the relation: the extended buffer is empty, the final extended
  tuple tracks the active buffer, every active tuple is matched by its
  embedded copy in arity, pointwise sets and rank-`0`-ness, and the active
  rank pool is bounded by the extended one.
* `extSim_init` — the two initial macro-states are related.
* `ExtSim.mReloc_toPreSlice_zeroBits` — the relocated pre-slices of an
  embedded active tuple have the same zero-bit coding, under positivity of the
  active fresh last rank `stepPool + i` (the extended one is then positive by
  `ExtSim.stepPool_add_extIdx_pos`).
* `ExtSim.green_zero_iff` / `ExtSim.red_zero_iff` — rank-`0` green/red
  membership agrees via `prune_zero_green_congr` / `prune_zero_red_congr`.
* `hzero_red_of_extSim` — **`hzero_red` transfers from the extended setup to
  the active setup**, given the run-level simulation and eventual positivity
  of the active fresh last ranks.
* `extSim_transition_of_finalComp` and `extSim_mRun` — the one-step transition
  and the run induction, with the successor's active-component data as
  explicit hypotheses.

## What is *not* derivable from `ExtSim` alone

`extSim_transition_of_finalComp` isolates the three remaining obligations
`harity`, `hsets`, `hrank` (comparison of the successor's active components,
i.e. of `prune`/`merge`/`rankShift` output).  They cannot be discharged for an
arbitrary `MergeStrategy`, and this is not an artefact of the formalization:

1. **The merge strategy sees raw ranks.**  `MergeStrategy.choose` is an
   arbitrary function of the pruned slice *with its rank values*, the global
   dominating rank `k` and the green set `G`.  Between the two setups the
   active tuple's pruned slice has the same sets and the same zero-bit pattern,
   but its fresh left-child ranks are shifted (the extended rank pool contains
   the extra buffer rank) and the global `k`/`G` may change (the final extended
   tuple contributes its own events, e.g. rank `sA.poolSize` or a fresh left
   rank).  A strategy can therefore choose different groupings, hence different
   successor arities and sets.
2. **The dense rerank is global.**  `finalComp.rank` is
   `rankShift (allRanks …)`, and `allRanks` concatenates *all* tuples, including
   the final extended buffer tuple.  Even with `identityMergeStrategy` (so the
   merged slices agree), a pruned rank of the buffer tuple that is smaller than
   every surviving active rank shifts all active ranks by one.  On the canonical
   `extMapState` shape the final extended tuple carries the old active
   `poolSize` as its right-child rank; if no inherited (right-child) rank
   survives in any active tuple and the final extended tuple keeps a nonempty
   right child, that rank is strictly below every surviving active rank (the
   smallest is at least `poolSize + 1`).  The active global minimum then has
   `rankShift = 0` while the extended one has `rankShift = 1`, so
   `rank_zero_iff` fails already after one transition.

A relation strong enough to survive `mTransition` must therefore additionally
track the raw pre-rerank rank order (e.g. compare raw ranks via an order
embedding) *and* constrain the merge strategy; the statements below are the
precise interface at which such an invariant has to plug in.
-/
@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open MacroState

variable {Q Symbol : Type*}

/-- `extIdx` is the canonical-index spelling of the embedding `extActiveIndex`
used in `PluginChecks`. -/
@[simp] lemma extIdx_eq_extActiveIndex [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (activeCount (Q := Q) (Symbol := Symbol) nba)) :
    extIdx nba i = extActiveIndex nba i :=
  Fin.ext rfl

namespace MComponent

/-- Pointwise set equality stated at `Fin.cast` indices. -/
lemma sets_cast_eq {pool pool' : ℕ} (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hsets : ∀ (n : ℕ) (hn : n < c.arity), c'.sets ⟨n, h.symm ▸ hn⟩ = c.sets ⟨n, hn⟩)
    (j : Fin c.arity) : c'.sets (Fin.cast h.symm j) = c.sets j := by
  have hidx : Fin.cast h.symm j = ⟨j.val, h.symm ▸ j.isLt⟩ := Fin.ext rfl
  rw [hidx]
  exact hsets j.val j.isLt

/-- Rank-`0` equivalence stated at `Fin.cast` indices. -/
lemma rank_zero_cast_iff {pool pool' : ℕ} (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hrank : ∀ (n : ℕ) (hn : n < c.arity),
      ((c'.rank ⟨n, h.symm ▸ hn⟩).val = 0 ↔ (c.rank ⟨n, hn⟩).val = 0))
    (j : Fin c.arity) : (c'.rank (Fin.cast h.symm j)).val = 0 ↔ (c.rank j).val = 0 := by
  have hidx : Fin.cast h.symm j = ⟨j.val, h.symm ▸ j.isLt⟩ := Fin.ext rfl
  rw [hidx]
  exact hrank j.val j.isLt

/-- Membership in `leftUnion`, with an explicit `Fin` witness. -/
lemma mem_leftUnion {pool : ℕ} (c : MComponent Q pool) (i : Fin c.arity) (q : Q) :
    q ∈ c.leftUnion i ↔ ∃ j : Fin c.arity, j.val < i.val ∧ q ∈ c.sets j := by
  simp only [leftUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨j, hj⟩, hjmem⟩
    exact ⟨j, hj, hjmem⟩
  · rintro ⟨j, hj, hjmem⟩
    exact ⟨⟨j, hj⟩, hjmem⟩

/-- Pointwise equal sets imply equal tracked sets. -/
lemma qt_congr {pool pool' : ℕ} (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hsets : ∀ (n : ℕ) (hn : n < c.arity), c'.sets ⟨n, h.symm ▸ hn⟩ = c.sets ⟨n, hn⟩) :
    c'.Qt = c.Qt := by
  ext q
  constructor
  · intro hq
    rw [mem_Qt] at hq ⊢
    obtain ⟨j, hj⟩ := hq
    refine ⟨Fin.cast h j, ?_⟩
    have h' : Fin.cast h.symm (Fin.cast h j) = j := by ext; simp
    have hset := sets_cast_eq c c' h hsets (Fin.cast h j)
    rw [h'] at hset
    rw [← hset]
    exact hj
  · intro hq
    rw [mem_Qt] at hq ⊢
    obtain ⟨j, hj⟩ := hq
    refine ⟨Fin.cast h.symm j, ?_⟩
    rw [sets_cast_eq c c' h hsets j]
    exact hj

/-- Pointwise equal sets imply equal left unions (indices transported by arity). -/
lemma leftUnion_congr {pool pool' : ℕ} (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hsets : ∀ (n : ℕ) (hn : n < c.arity), c'.sets ⟨n, h.symm ▸ hn⟩ = c.sets ⟨n, hn⟩)
    (i : Fin c.arity) : c'.leftUnion (Fin.cast h.symm i) = c.leftUnion i := by
  ext q
  rw [mem_leftUnion, mem_leftUnion]
  constructor
  · rintro ⟨j, hjlt, hjmem⟩
    refine ⟨Fin.cast h j, ?_, ?_⟩
    · simpa using hjlt
    · have hset := sets_cast_eq c c' h hsets (Fin.cast h j)
      rw [show Fin.cast h.symm (Fin.cast h j) = j from Fin.ext rfl] at hset
      rw [← hset]
      exact hjmem
  · rintro ⟨j, hjlt, hjmem⟩
    refine ⟨Fin.cast h.symm j, ?_, ?_⟩
    · simpa using hjlt
    · rw [sets_cast_eq c c' h hsets j]
      exact hjmem

/-- Pointwise equal sets imply equal reduced successors. -/
lemma reducedSucc_congr {pool pool' : ℕ} (nba : NA.Buchi Q Symbol)
    (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hsets : ∀ (n : ℕ) (hn : n < c.arity), c'.sets ⟨n, h.symm ▸ hn⟩ = c.sets ⟨n, hn⟩)
    (i : Fin c.arity) (x : Symbol) :
    c'.reducedSucc nba (Fin.cast h.symm i) x = c.reducedSucc nba i x := by
  unfold MComponent.reducedSucc
  rw [sets_cast_eq c c' h hsets i, leftUnion_congr c c' h hsets i]

/-- Pointwise equal sets imply equal accepting children. -/
lemma leftChild_congr {pool pool' : ℕ} (nba : NA.Buchi Q Symbol)
    (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hsets : ∀ (n : ℕ) (hn : n < c.arity), c'.sets ⟨n, h.symm ▸ hn⟩ = c.sets ⟨n, hn⟩)
    (i : Fin c.arity) (x : Symbol) :
    c'.leftChild nba (Fin.cast h.symm i) x = c.leftChild nba i x := by
  unfold MComponent.leftChild
  rw [reducedSucc_congr nba c c' h hsets i x]

/-- Pointwise equal sets imply equal non-accepting children. -/
lemma rightChild_congr {pool pool' : ℕ} (nba : NA.Buchi Q Symbol)
    (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hsets : ∀ (n : ℕ) (hn : n < c.arity), c'.sets ⟨n, h.symm ▸ hn⟩ = c.sets ⟨n, hn⟩)
    (i : Fin c.arity) (x : Symbol) :
    c'.rightChild nba (Fin.cast h.symm i) x = c.rightChild nba i x := by
  unfold MComponent.rightChild
  rw [reducedSucc_congr nba c c' h hsets i x]

/-- `stepSplit` commutes with the arity transport. -/
lemma stepSplit_cast {pool pool' : ℕ} (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity) (hc : c.arity * 2 = c'.arity * 2)
    (j : Fin (c.arity * 2)) :
    c'.stepSplit (Fin.cast hc j) =
      (Fin.cast h.symm (c.stepSplit j).1, (c.stepSplit j).2) := by
  apply Prod.ext <;> apply Fin.ext
  · simp [MComponent.stepSplit, finProdFinEquiv]
  · simp [MComponent.stepSplit, finProdFinEquiv]

/-- The stepped sets agree pointwise under an arity transport. -/
lemma stepSet_congr {pool pool' : ℕ} (nba : NA.Buchi Q Symbol)
    (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hsets : ∀ (n : ℕ) (hn : n < c.arity), c'.sets ⟨n, h.symm ▸ hn⟩ = c.sets ⟨n, hn⟩)
    (hc : c.arity * 2 = c'.arity * 2) (x : Symbol) (j : Fin (c.arity * 2)) :
    c'.stepSet nba x (Fin.cast hc j) =
      c.stepSet nba x j := by
  have hsp := stepSplit_cast c c' h hc j
  by_cases hp : (c.stepSplit j).2.val = 0
  · have hp' : (c'.stepSplit (Fin.cast hc j)).2.val = 0 := by rw [hsp]; exact hp
    rw [MComponent.stepSet_left nba c' x hp', MComponent.stepSet_left nba c x hp, hsp]
    simpa using leftChild_congr nba c c' h hsets (c.stepSplit j).1 x
  · have hp' : ¬ (c'.stepSplit (Fin.cast hc j)).2.val = 0 := by rw [hsp]; exact hp
    rw [MComponent.stepSet_right nba c' x hp', MComponent.stepSet_right nba c x hp, hsp]
    simpa using rightChild_congr nba c c' h hsets (c.stepSplit j).1 x

/-- Stepped ranks agree on being `0` under an arity transport. -/
lemma stepRank_zero_iff {pool pool' : ℕ} (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hrank : ∀ (n : ℕ) (hn : n < c.arity),
      ((c'.rank ⟨n, h.symm ▸ hn⟩).val = 0 ↔ (c.rank ⟨n, hn⟩).val = 0))
    (off off' ps ps' : ℕ)
    (h1 : pool + off + c.arity ≤ ps) (h2 : pool' + off' + c'.arity ≤ ps')
    (hc : c.arity * 2 = c'.arity * 2) (j : Fin (c.arity * 2)) :
    (c'.stepRank off' ps' h2 (Fin.cast hc j)).val = 0 ↔
      (c.stepRank off ps h1 j).val = 0 := by
  have hsp := stepSplit_cast c c' h hc j
  by_cases hp : (c.stepSplit j).2.val = 0
  · have hp' : (c'.stepSplit (Fin.cast hc j)).2.val
        = 0 := by rw [hsp]; exact hp
    rw [MComponent.stepRank_left c' off' ps' h2 hp', MComponent.stepRank_left c off ps h1 hp]
    have hlt : (c.stepSplit j).1.val < c.arity := (c.stepSplit j).1.isLt
    have hle : c.arity ≤ pool := arity_le_poolSize c
    have hle' : c'.arity ≤ pool' := arity_le_poolSize c'
    have hp1 : (c'.stepSplit (Fin.cast hc j)).1.val
        = (c.stepSplit j).1.val := by rw [hsp]; simp
    change pool' + off' + (c'.stepSplit (Fin.cast hc j)).1.val = 0 ↔
      pool + off + (c.stepSplit j).1.val = 0
    rw [hp1]
    omega
  · have hp' : ¬ (c'.stepSplit (Fin.cast hc j)).2.val
        = 0 := by rw [hsp]; exact hp
    rw [MComponent.stepRank_right c' off' ps' h2 hp', MComponent.stepRank_right c off ps h1 hp]
    have hidx1 : (c'.stepSplit (Fin.cast hc j)).1
        = Fin.cast h.symm (c.stepSplit j).1 := congrArg Prod.fst hsp
    change (c'.rank (c'.stepSplit (Fin.cast hc j)).1).val = 0 ↔
      (c.rank (c.stepSplit j).1).val = 0
    rw [hidx1]
    exact rank_zero_cast_iff c c' h hrank (c.stepSplit j).1


/-- `List.ofFn` over two index types related by an arity equality. -/
lemma ofFn_congr_arity {α : Type*} {m m' : ℕ} (hc : m = m')
    (f : Fin m → α) (g : Fin m' → α)
    (hf : ∀ j : Fin m, g (Fin.cast hc j) = f j) :
    List.ofFn g = List.ofFn f := by
  apply List.ext_getElem
  · simp [hc]
  · intro n h1 h2
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have h1' : n < m' := by simpa using h1
    have h2' : n < m := by simpa using h2
    have hidx : (⟨n, h1'⟩ : Fin m') = Fin.cast hc ⟨n, h2'⟩ := Fin.ext rfl
    rw [hidx]
    exact hf ⟨n, h2'⟩

/-- The zero-bit coding of the stepped pre-slice agrees under an arity
and rank-`0` transport. -/
lemma step_zeroBits_congr [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (nba : NA.Buchi Q Symbol) {pool pool' : ℕ}
    (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hsets : ∀ (n : ℕ) (hn : n < c.arity), c'.sets ⟨n, h.symm ▸ hn⟩ = c.sets ⟨n, hn⟩)
    (hrank : ∀ (n : ℕ) (hn : n < c.arity),
      ((c'.rank ⟨n, h.symm ▸ hn⟩).val = 0 ↔ (c.rank ⟨n, hn⟩).val = 0))
    (x : Symbol) (off off' ps ps' : ℕ)
    (h1 : pool + off + c.arity ≤ ps) (h2 : pool' + off' + c'.arity ≤ ps') :
    (MComponent.step nba c' x off' ps' h2).toPreSlice.map (zeroBit (Q := Q)) =
      (MComponent.step nba c x off ps h1).toPreSlice.map (zeroBit (Q := Q)) := by
  classical
  have hc : c.arity * 2 = c'.arity * 2 := by rw [h]
  unfold MComponent.toPreSlice
  rw [List.map_ofFn, List.map_ofFn]
  refine ofFn_congr_arity hc
    (fun j : Fin (c.arity * 2) => zeroBit (Q := Q) ⟨(MComponent.step nba c x off ps h1).sets j,
      ((MComponent.step nba c x off ps h1).rank j).val⟩)
    (fun j' : Fin (c'.arity * 2) =>
      zeroBit (Q := Q) ⟨(MComponent.step nba c' x off' ps' h2).sets j',
        ((MComponent.step nba c' x off' ps' h2).rank j').val⟩) ?_
  intro j
  have hset := stepSet_congr nba c c' h hsets hc x j
  have hz := stepRank_zero_iff c c' h hrank off off' ps ps' h1 h2 hc j
  simp only [MComponent.step, zeroBit, hset]
  change (decide (stepSet nba c x j).Nonempty,
      decide ((c'.stepRank off' ps' h2 (Fin.cast hc j)).val = 0)) =
    (decide (stepSet nba c x j).Nonempty, decide ((c.stepRank off ps h1 j).val = 0))
  rw [decide_eq_decide.mpr hz]

/-- The zero-bit coding of the stepped pre-slice after removing walls agrees
under an arity and rank-`0` transport. -/
lemma step_sdiff_zeroBits_congr [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (nba : NA.Buchi Q Symbol) {pool pool' : ℕ}
    (c : MComponent Q pool) (c' : MComponent Q pool')
    (h : c'.arity = c.arity)
    (hsets : ∀ (n : ℕ) (hn : n < c.arity), c'.sets ⟨n, h.symm ▸ hn⟩ = c.sets ⟨n, hn⟩)
    (hrank : ∀ (n : ℕ) (hn : n < c.arity),
      ((c'.rank ⟨n, h.symm ▸ hn⟩).val = 0 ↔ (c.rank ⟨n, hn⟩).val = 0))
    (x : Symbol) (off off' ps ps' : ℕ)
    (h1 : pool + off + c.arity ≤ ps) (h2 : pool' + off' + c'.arity ≤ ps')
    (W W' : Set Q) (hW : W' = W) :
    (MComponent.step nba c' x off' ps' h2).toPreSlice.map
        (fun e => zeroBit (Q := Q) ⟨e.s \ W', e.r⟩) =
      (MComponent.step nba c x off ps h1).toPreSlice.map
        (fun e => zeroBit (Q := Q) ⟨e.s \ W, e.r⟩) := by
  classical
  have hc : c.arity * 2 = c'.arity * 2 := by rw [h]
  unfold MComponent.toPreSlice
  rw [List.map_ofFn, List.map_ofFn]
  refine ofFn_congr_arity hc
    (fun j : Fin (c.arity * 2) => zeroBit (Q := Q) ⟨(MComponent.step nba c x off ps h1).sets j \ W,
      ((MComponent.step nba c x off ps h1).rank j).val⟩)
    (fun j' : Fin (c'.arity * 2) =>
      zeroBit (Q := Q) ⟨(MComponent.step nba c' x off' ps' h2).sets j' \ W',
        ((MComponent.step nba c' x off' ps' h2).rank j').val⟩) ?_
  intro j
  have hset := stepSet_congr nba c c' h hsets hc x j
  have hz := stepRank_zero_iff c c' h hrank off off' ps ps' h1 h2 hc j
  simp only [MComponent.step, zeroBit, hset, hW]
  change (decide ((stepSet nba c x j \ W).Nonempty),
      decide ((c'.stepRank off' ps' h2 (Fin.cast hc j)).val = 0)) =
    (decide ((stepSet nba c x j \ W).Nonempty), decide ((c.stepRank off ps h1 j).val = 0))
  rw [decide_eq_decide.mpr hz]

end MComponent


/-! ## The simulation relation -/

/-- **Run-level simulation between the active setup and the extended setup.**

`ExtSim nba sA sE` says that `sE` is an extended-setup macro-state that behaves
like `sA` for every purpose relevant to the rank-`0` prune analysis:

* the extended buffer is empty, and the final extended tuple tracks exactly the
  active buffer (`buffer_Qt`);
* every active tuple is matched by its embedded copy `extIdx nba i` (the
  canonical-index spelling of `extActiveIndex`, see
  `extIdx_eq_extActiveIndex`): same arity, the same sets pointwise, and
  corresponding ranks agree on being `0`;
* the active rank pool is at most the extended one (`poolSize_le`).

`poolSize_le` is what supplies the positivity of the *extended* fresh last rank
`stepPool + extIdx i` from the (eventually true) positivity of the active one;
positivity of `sE.poolSize` itself is deliberately *not* a field, because an
all-empty reachable macro-state can have rank pool `0` in both setups and would
otherwise make the relation uninhabited. -/
structure ExtSim [Fintype Q] (nba : NA.Buchi Q Symbol)
    (sA : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (sE : MacroState Q (extSetup (Q := Q) (Symbol := Symbol) nba)) : Prop where
  /-- The extended buffer is empty. -/
  buffer_eq_empty : sE.buffer = ∅
  /-- The active rank pool embeds into the extended one. -/
  poolSize_le : sA.poolSize ≤ sE.poolSize
  /-- The embedded active component has the same arity. -/
  arity_eq : ∀ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
    (sE.comps (extIdx nba i)).arity = (sA.comps i).arity
  /-- The embedded active component has the same sets pointwise. -/
  sets_eq : ∀ (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (n : ℕ) (hn : n < (sA.comps i).arity),
    (sE.comps (extIdx nba i)).sets ⟨n, (arity_eq i).symm ▸ hn⟩ = (sA.comps i).sets ⟨n, hn⟩
  /-- Corresponding ranks agree on being `0`. -/
  rank_zero_iff : ∀ (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (n : ℕ) (hn : n < (sA.comps i).arity),
    (((sE.comps (extIdx nba i)).rank ⟨n, (arity_eq i).symm ▸ hn⟩).val = 0 ↔
      ((sA.comps i).rank ⟨n, hn⟩).val = 0)
  /-- The final extended tuple tracks the active buffer. -/
  buffer_Qt : (sE.comps (extBufferIndex nba)).Qt = sA.buffer

namespace ExtSim

variable [Fintype Q] {nba : NA.Buchi Q Symbol}
variable {sA : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)}
variable {sE : MacroState Q (extSetup (Q := Q) (Symbol := Symbol) nba)}

/-- The initial states are related. -/
theorem init :
    ExtSim nba (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
      (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- extended buffer empty
    have hU := sccPreserving_U_eq_univ nba (extSetup nba) (extSetup_sccPreserving nba)
    have hU' : (⋃ i, (extSetup nba).prt i) = Set.univ := by simpa [Relocate.U] using hU
    simp only [MacroState.mInit]
    rw [hU', Set.sdiff_univ]
  · -- pool sizes
    change (activeSCCSetup nba).m ≤ (extSetup nba).m
    rw [show (extSetup nba).m = (activeSCCSetup nba).m + 1 from rfl]
    omega
  · -- arities
    intro i
    simp only [MacroState.mInit]
  · -- sets
    intro i n hn
    simp only [MacroState.mInit]
    rw [show (extSetup nba).prt (extIdx nba i) = (activeSCCSetup nba).prt i from
      extSetup_prt_extIdx nba i]
  · -- rank zero
    intro i n hn
    simp only [MacroState.mInit]
    rw [extIdx_val]
  · -- buffer tracked by the final tuple
    ext q
    simp only [MacroState.mInit, MComponent.mem_Qt]
    constructor
    · rintro ⟨j, hq, hprt⟩
      refine ⟨hq, ?_⟩
      rw [activeSCCSetup_prt_union]
      rw [extSetup_buffer_prt] at hprt
      exact fun hcomp => hcomp hprt
    · rintro ⟨hq, hnotU⟩
      refine ⟨⟨0, by omega⟩, hq, ?_⟩
      rw [extSetup_buffer_prt]
      by_contra hrej
      exact hnotU (by rw [activeSCCSetup_prt_union]; exact hrej)

end ExtSim

/-- The two initial macro-states are related (`ExtSim.init`, named for the
run-level interface). -/
theorem extSim_init [Fintype Q] (nba : NA.Buchi Q Symbol) :
    ExtSim nba (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
      (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) :=
  ExtSim.init

/-- Every positive total arity is witnessed by a positive component arity. -/
lemma exists_arity_pos_of_totalArity_pos {σ : ModularSetup Q} (s : MacroState Q σ)
    (h : 0 < s.totalArity) : ∃ i, 0 < (s.comps i).arity := by
  by_contra hcon
  have hforall : ∀ i, (s.comps i).arity = 0 := fun i =>
    Nat.eq_zero_of_not_pos (fun hpos => hcon ⟨i, hpos⟩)
  have hzero : ∀ (n : ℕ) (hn : n ≤ σ.m), s.offsetNat n hn = 0 := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
      intro hn
      rw [MacroState.offsetNat_succ, ih (Nat.le_of_succ_le hn),
        hforall ⟨n, Nat.lt_of_succ_le hn⟩, Nat.add_zero]
  have htot : s.totalArity = 0 := by
    unfold MacroState.totalArity
    exact hzero σ.m le_rfl
  omega

namespace ExtSim

variable [Fintype Q] {nba : NA.Buchi Q Symbol}
variable {sA : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)}
variable {sE : MacroState Q (extSetup (Q := Q) (Symbol := Symbol) nba)}

/-- The embedded active component tracks the same states. -/
lemma comps_Qt (h : ExtSim nba sA sE)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    (sE.comps (extIdx nba i)).Qt = (sA.comps i).Qt :=
  MComponent.qt_congr (sA.comps i) (sE.comps (extIdx nba i)) (h.arity_eq i) (h.sets_eq i)

/-- The stepped embedded active component tracks the same states. -/
lemma mStep_Qt (h : ExtSim nba sA sE) (x : Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    ((mStep nba sE x).comps (extIdx nba i)).Qt = ((mStep nba sA x).comps i).Qt := by
  change (MComponent.step nba (sE.comps (extIdx nba i)) x (sE.offset (extIdx nba i))
    sE.stepPool _).Qt = (MComponent.step nba (sA.comps i) x (sA.offset i) sA.stepPool _).Qt
  rw [MComponent.step_Qt, MComponent.step_Qt, comps_Qt h i]

/-- The stepped final extended tuple tracks the active buffer image. -/
lemma mStep_buffer_Qt (h : ExtSim nba sA sE) (x : Symbol) :
    ((mStep nba sE x).comps (extBufferIndex nba)).Qt = nba.setImage sA.buffer x := by
  change (MComponent.step nba (sE.comps (extBufferIndex nba)) x (sE.offset (extBufferIndex nba))
    sE.stepPool _).Qt = nba.setImage sA.buffer x
  rw [MComponent.step_Qt, h.buffer_Qt]

/-- The wrongly-placed sets of an embedded active tuple agree. -/
lemma Wi (h : ExtSim nba sA sE) (x : Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    Relocate.Wi (extSetup nba) (mStep nba sE x).comps (extIdx nba i)
      = Relocate.Wi (activeSCCSetup nba) (mStep nba sA x).comps i := by
  unfold Relocate.Wi
  rw [mStep_Qt h x i, extSetup_prt_extIdx nba i]

/-- The relocation walls of the two setups agree. -/
lemma Wall (h : ExtSim nba sA sE) (x : Symbol) :
    Relocate.Wall (extSetup nba) (mStep nba sE x).comps (mStep nba sE x).buffer
      = Relocate.Wall (activeSCCSetup nba) (mStep nba sA x).comps (mStep nba sA x).buffer := by
  classical
  have hbufE : (mStep nba sE x).buffer = ∅ := by
    change nba.setImage sE.buffer x = ∅
    rw [h.buffer_eq_empty]
    simp only [LTS.setImage_empty]
  have hW0E : Relocate.W0 (extSetup nba) (mStep nba sE x).buffer = ∅ := by
    unfold Relocate.W0
    rw [hbufE, Set.empty_inter]
  have hU : Relocate.U (activeSCCSetup nba) = (rejectingStates nba)ᶜ := by
    unfold Relocate.U
    rw [activeSCCSetup_prt_union]
    rfl
  have hW0A : Relocate.W0 (activeSCCSetup nba) (mStep nba sA x).buffer
      = nba.setImage sA.buffer x \ rejectingStates nba := by
    unfold Relocate.W0
    change nba.setImage sA.buffer x ∩ Relocate.U (activeSCCSetup nba) = _
    rw [hU]
    rfl
  have hWiBuf : Relocate.Wi (extSetup nba) (mStep nba sE x).comps (extBufferIndex nba)
      = nba.setImage sA.buffer x \ rejectingStates nba := by
    unfold Relocate.Wi
    rw [mStep_buffer_Qt h x, extSetup_buffer_prt]
  unfold Relocate.Wall
  rw [hW0E, Set.empty_union, hW0A]
  rw [extReloc_iUnion_extSetup (nba := nba)
    (f := fun j => Relocate.Wi (extSetup nba) (mStep nba sE x).comps j)]
  rw [show (⋃ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
        Relocate.Wi (extSetup nba) (mStep nba sE x).comps (extIdx nba i))
      = (⋃ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
        Relocate.Wi (activeSCCSetup nba) (mStep nba sA x).comps i) from
    Set.iUnion_congr (fun i => Wi h x i)]
  rw [hWiBuf]
  exact Set.union_comm _ _

/-- The fresh rightmost sets of an embedded active tuple agree. -/
lemma Snew (h : ExtSim nba sA sE) (x : Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    Relocate.Snew (extSetup nba) (mStep nba sE x).comps (mStep nba sE x).buffer (extIdx nba i)
      = Relocate.Snew (activeSCCSetup nba) (mStep nba sA x).comps (mStep nba sA x).buffer i := by
  unfold Relocate.Snew
  rw [Wall h x, extSetup_prt_extIdx nba i, mStep_Qt h x i]

/-- The kept (relocated) step entries of an embedded active tuple have the same
zero-bit coding. -/
lemma step_sdiff_zeroBits [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (h : ExtSim nba sA sE) (x : Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    (((mStep nba sA x).comps i).toPreSlice.map
        (fun e => zeroBit (Q := Q) ⟨e.s \ Relocate.Wi (activeSCCSetup nba)
          (mStep nba sA x).comps i, e.r⟩))
      = (((mStep nba sE x).comps (extIdx nba i)).toPreSlice.map
        (fun e => zeroBit (Q := Q) ⟨e.s \ Relocate.Wi (extSetup nba)
          (mStep nba sE x).comps (extIdx nba i), e.r⟩)) := by
  classical
  have hWi := Wi h x i
  have h1 : sA.poolSize + sA.offset i + (sA.comps i).arity ≤ sA.stepPool := by
    have := sA.offset_add_arity_le_total i
    simp only [MacroState.stepPool]
    omega
  have h2 : sE.poolSize + sE.offset (extIdx nba i) + (sE.comps (extIdx nba i)).arity
      ≤ sE.stepPool := by
    have := sE.offset_add_arity_le_total (extIdx nba i)
    simp only [MacroState.stepPool]
    omega
  have hgen := MComponent.step_sdiff_zeroBits_congr (dec := dec) nba
    (sA.comps i) (sE.comps (extIdx nba i)) (h.arity_eq i) (h.sets_eq i) (h.rank_zero_iff i)
    x (sA.offset i) (sE.offset (extIdx nba i)) sA.stepPool sE.stepPool h1 h2
    (Relocate.Wi (activeSCCSetup nba) (mStep nba sA x).comps i)
    (Relocate.Wi (extSetup nba) (mStep nba sE x).comps (extIdx nba i)) hWi
  simpa only [MacroState.mStep] using hgen.symm

/-- **The relocated active tuple has the same `zeroBit` pre-slice in the two
setups**, provided the fresh last ranks are positive on both sides. -/
lemma mReloc_toPreSlice_zeroBits [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (h : ExtSim nba sA sE) (x : Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (hposA : 0 < sA.stepPool + (i : ℕ))
    (hposE : 0 < sE.stepPool + (extIdx nba i : ℕ)) :
    ((mReloc nba sA x).comps i).toPreSlice.map (zeroBit (Q := Q)) =
      ((mReloc nba sE x).comps (extIdx nba i)).toPreSlice.map (zeroBit (Q := Q)) := by
  classical
  rw [mReloc_toPreSlice nba sA x i, mReloc_toPreSlice nba sE x (extIdx nba i)]
  rw [List.map_append, List.map_append, List.map_map, List.map_map]
  congr 1
  · exact step_sdiff_zeroBits h x i
  · simp only [List.map_cons, List.map_nil]
    rw [List.singleton_inj]
    have hS : Relocate.Snew (extSetup nba) (mStep nba sE x).comps
          (nba.setImage sE.buffer x) (extIdx nba i)
        = Relocate.Snew (activeSCCSetup nba) (mStep nba sA x).comps
          (nba.setImage sA.buffer x) i := by
      simpa only [MacroState.mStep] using Snew h x i
    have hzA : ¬ ((mStep nba sA x).poolSize + (i : ℕ) = 0) := by
      change ¬ (sA.stepPool + (i : ℕ) = 0)
      omega
    have hzE : ¬ ((mStep nba sE x).poolSize + (extIdx nba i : ℕ) = 0) := by
      change ¬ (sE.stepPool + (extIdx nba i : ℕ) = 0)
      omega
    simp only [zeroBit, hS, hzA, hzE]

/-- Rank `0` is green in an active tuple iff it is green in the embedded
extended tuple, under positivity of the fresh last ranks. -/
lemma green_zero_iff [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (h : ExtSim nba sA sE) (x : Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (hposA : 0 < sA.stepPool + (i : ℕ))
    (hposE : 0 < sE.stepPool + (extIdx nba i : ℕ)) :
    (0 ∈ (mPruneOf nba sA x dec i).green ↔
      0 ∈ (mPruneOf nba sE x dec (extIdx nba i)).green) :=
  prune_zero_green_congr (dec := dec) (mReloc_toPreSlice_zeroBits h x i hposA hposE)

/-- Rank `0` is red in an active tuple iff it is red in the embedded extended
tuple, under positivity of the fresh last ranks. -/
lemma red_zero_iff [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (h : ExtSim nba sA sE) (x : Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (hposA : 0 < sA.stepPool + (i : ℕ))
    (hposE : 0 < sE.stepPool + (extIdx nba i : ℕ)) :
    (0 ∈ (mPruneOf nba sA x dec i).red ↔
      0 ∈ (mPruneOf nba sE x dec (extIdx nba i)).red) :=
  prune_zero_red_congr (dec := dec) (mReloc_toPreSlice_zeroBits h x i hposA hposE)

/-- The extended fresh last rank is positive whenever the active one is. -/
lemma stepPool_add_extIdx_pos (h : ExtSim nba sA sE)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (hpos : 0 < sA.stepPool + (i : ℕ)) :
    0 < sE.stepPool + (extIdx nba i : ℕ) := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · have hact : 0 < sA.poolSize + sA.totalArity := by
      simpa [MacroState.stepPool, hi] using hpos
    by_cases htot : 0 < sA.totalArity
    · obtain ⟨j, hj⟩ := exists_arity_pos_of_totalArity_pos sA htot
      have hle : (sA.comps j).arity ≤ sE.poolSize := by
        rw [← h.arity_eq j]
        exact MComponent.arity_le_poolSize (sE.comps (extIdx nba j))
      have hposE : 0 < sE.poolSize := lt_of_lt_of_le hj hle
      simp only [MacroState.stepPool]
      omega
    · have hpool : 0 < sA.poolSize := by omega
      have hposE : 0 < sE.poolSize := lt_of_lt_of_le hpool h.poolSize_le
      simp only [MacroState.stepPool]
      omega
  · simp only [MacroState.stepPool, extIdx_val]
    omega

end ExtSim


/-! ## Transferring rank-`0` red-finiteness -/

/-- **`hzero_red` transfers from the extended setup to the active setup**, given
a run-level simulation and eventual positivity of the active fresh last ranks.

Mechanism, for a fixed active tuple `i`:

* green: if rank `0` is green infinitely often in the active tuple, the
  positivity hypothesis makes the *nondegenerate* times (`0 < stepPool + i`)
  cofinite.  At a nondegenerate time, `ExtSim.green_zero_iff` identifies rank-`0`
  green in the active tuple with rank-`0` green in the embedded extended tuple.
  At a *degenerate* time (`stepPool + i = 0`, only possible for `i = 0` with an
  empty active rank pool) the relocated pre-slice consists of the single
  `Snew` entry of rank `0`; a single entry is never green (`green` needs rank
  `0` both in the slice and at an empty position), so degenerate times cannot
  contribute to the frequent green.  Hence rank `0` is green infinitely often
  in the extended tuple, and the extended `hzero_red` applies.
* red: the extended `hzero_red` gives eventual absence of red rank `0` at the
  embedded tuple; `ExtSim.red_zero_iff` transfers this back at nondegenerate
  times, which are eventually all times by the positivity hypothesis.

The extended freshness `0 < stepPool_E + extIdx i` needed by the congruence is
derived from `ExtSim.stepPool_add_extIdx_pos` (using `poolSize_le`), never assumed
separately. -/
theorem hzero_red_of_extSim [Fintype Q] [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hsim : ∀ n, ExtSim nba
      (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
      (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n))
    (hpos : ∀ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
      ∀ᶠ n in atTop,
        0 < (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
          w n).stepPool + (i : ℕ))
    (hzero_ext : ∀ j : Fin (extSetup (Q := Q) (Symbol := Symbol) nba).m,
      (∃ᶠ n in atTop, 0 ∈ (mPruneOf nba
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec j).green) →
      ∀ᶠ n in atTop, 0 ∉ (mPruneOf nba
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec j).red)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (hgreen : ∃ᶠ n in atTop, 0 ∈ (mPruneOf nba
      (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
      (w n) dec i).green) :
    ∀ᶠ n in atTop, 0 ∉ (mPruneOf nba
      (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
      (w n) dec i).red := by
  classical
  have hfreqExt : ∃ᶠ n in atTop, 0 ∈ (mPruneOf nba
      (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n)
      (w n) dec (extIdx nba i)).green := by
    refine (hgreen.and_eventually (hpos i)).mono ?_
    rintro n ⟨hg, hp⟩
    exact (ExtSim.green_zero_iff (hsim n) (w n) i hp
      (ExtSim.stepPool_add_extIdx_pos (hsim n) i hp)).mp hg
  have hredExt := hzero_ext (extIdx nba i) hfreqExt
  refine (hredExt.and (hpos i)).mono ?_
  rintro n ⟨hre, hp⟩ hra
  exact hre ((ExtSim.red_zero_iff (hsim n) (w n) i hp
    (ExtSim.stepPool_add_extIdx_pos (hsim n) i hp)).mp hra)



/-! ## The relocated and merged buffer components

The final extended tuple survives `prune`/`merge` with exactly the tracked
states of its relocated component (`finalComp_Qt_subset` and
`mReloc_Qt_subset_finalComp`), so the following buffer statements are
independent of the merge strategy. -/

namespace ExtSim

variable [Fintype Q] {nba : NA.Buchi Q Symbol}
variable {sA : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)}
variable {sE : MacroState Q (extSetup (Q := Q) (Symbol := Symbol) nba)}

/-- The extended relocated buffer is empty (the extended setup covers `Q`). -/
lemma mReloc_buffer_eq_empty (_h : ExtSim nba sA sE) (x : Symbol) :
    (mReloc nba sE x).buffer = ∅ := by
  change Relocate.Bcircle (extSetup nba) (mStep nba sE x).comps (mStep nba sE x).buffer = ∅
  rw [Relocate.Bcircle_eq]
  have hU := sccPreserving_U_eq_univ nba (extSetup nba) (extSetup_sccPreserving nba)
  have hU' : Relocate.U (extSetup nba) = Set.univ := by simpa [Relocate.U] using hU
  rw [hU', Set.compl_univ, Set.inter_empty]

/-- The extended transition buffer is empty. -/
lemma mTransition_buffer_eq_empty (h : ExtSim nba sA sE) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (mTransition nba sE x dec σs).buffer = ∅ := by
  change (mReloc nba sE x).buffer = ∅
  exact mReloc_buffer_eq_empty h x

/-- The relocated final extended tuple tracks exactly the active buffer. -/
lemma mReloc_buffer_Qt
    (h : ExtSim nba sA sE) (x : Symbol) :
    ((mReloc nba sE x).comps (extBufferIndex nba)).Qt
      = (mReloc nba sA x).buffer := by
  classical
  change ((mStep nba sE x).relocatedComp (extBufferIndex nba)).Qt
      = Relocate.Bcircle (activeSCCSetup nba) (mStep nba sA x).comps (mStep nba sA x).buffer
  rw [StepState.relocatedComp_Qt (mStep nba sE x) (extBufferIndex nba),
    mStep_buffer_Qt h x, Wall h x, extSetup_buffer_prt, Relocate.Bcircle_eq]
  have hU : Relocate.U (activeSCCSetup nba) = (rejectingStates nba)ᶜ := by
    unfold Relocate.U
    rw [activeSCCSetup_prt_union]
    rfl
  rw [hU]
  ext q
  simp only [Relocate.Wall, Relocate.W0, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_compl_iff]
  tauto

/-- The merged final extended tuple still tracks exactly the active buffer. -/
lemma finalComp_buffer_Qt [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (h : ExtSim nba sA sE) (x : Symbol) (σs : MergeStrategy Q) :
    (finalComp nba sE x dec σs (extBufferIndex nba)).Qt
      = (mTransition nba sA x dec σs).buffer := by
  have hEq : (finalComp nba sE x dec σs (extBufferIndex nba)).Qt
      = ((mReloc nba sE x).comps (extBufferIndex nba)).Qt := by
    apply Set.Subset.antisymm
    · exact finalComp_Qt_subset nba sE x dec σs (extBufferIndex nba)
    · exact mReloc_Qt_subset_finalComp nba sE x dec σs (extBufferIndex nba)
  rw [hEq, mReloc_buffer_Qt h x]
  rfl

/-- The successor rank pool of the extended setup is at least the active one,
provided the embedded active components of the successor have the same arity. -/
lemma mPool_le_of_active_arity_eq [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (x : Symbol) (σs : MergeStrategy Q)
    (harity : ∀ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
      (finalComp nba sE x dec σs (extIdx nba i)).arity
        = (finalComp nba sA x dec σs i).arity) :
    (mTransition nba sA x dec σs).poolSize ≤ (mTransition nba sE x dec σs).poolSize := by
  classical
  change (allRanks nba sA x dec σs).length ≤ (allRanks nba sE x dec σs).length
  rw [allRanks, allRanks, List.length_flatten, List.length_flatten,
    List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, List.length_map]
  change (∑ i : Fin (activeCount (Q := Q) (Symbol := Symbol) nba),
      (mergedSlices nba sA x dec σs i).length)
    ≤ ∑ j : Fin (activeCount (Q := Q) (Symbol := Symbol) nba + 1),
      (mergedSlices nba sE x dec σs j).length
  rw [Fin.sum_univ_castSucc (f := fun j : Fin (activeCount (Q := Q) (Symbol := Symbol) nba + 1) =>
    (mergedSlices nba sE x dec σs j).length)]
  have hb : (∑ i : Fin (activeCount (Q := Q) (Symbol := Symbol) nba),
      (mergedSlices nba sA x dec σs i).length)
      = ∑ i : Fin (activeCount (Q := Q) (Symbol := Symbol) nba),
        (mergedSlices nba sE x dec σs (Fin.castSucc i)).length := by
    apply Finset.sum_congr rfl
    intro i _
    have hidx : extIdx nba i = Fin.castSucc i := Fin.ext rfl
    have h := harity i
    change (mergedSlices nba sE x dec σs (extIdx nba i)).length
        = (mergedSlices nba sA x dec σs i).length at h
    rw [hidx] at h
    exact h.symm
  rw [hb]
  omega

/-- **One transition preserves the relation**, provided the successor's active
components and rank pool satisfy the relation's component fields.

The merge strategy and the global dense rerank make the three component hypotheses
genuinely extra data: `harity`/`hsets`/`hrank` compare the per-tuple
`prune`/`merge`/`rankShift` output; the successor rank-pool comparison follows
from `harity`, and the buffer fields are automatic. -/
theorem extSim_transition_of_finalComp [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (h : ExtSim nba sA sE) (x : Symbol) (σs : MergeStrategy Q)
    (harity : ∀ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
      (finalComp nba sE x dec σs (extIdx nba i)).arity
        = (finalComp nba sA x dec σs i).arity)
    (hsets : ∀ (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
      (n : ℕ) (hn : n < (finalComp nba sA x dec σs i).arity),
      (finalComp nba sE x dec σs (extIdx nba i)).sets ⟨n, (harity i).symm ▸ hn⟩
        = (finalComp nba sA x dec σs i).sets ⟨n, hn⟩)
    (hrank : ∀ (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
      (n : ℕ) (hn : n < (finalComp nba sA x dec σs i).arity),
      (((finalComp nba sE x dec σs (extIdx nba i)).rank ⟨n, (harity i).symm ▸ hn⟩).val = 0 ↔
        ((finalComp nba sA x dec σs i).rank ⟨n, hn⟩).val = 0)) :
    ExtSim nba (mTransition nba sA x dec σs) (mTransition nba sE x dec σs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mTransition_buffer_eq_empty h x dec σs
  · exact mPool_le_of_active_arity_eq x σs harity
  · intro i
    exact harity i
  · intro i n hn
    exact hsets i n hn
  · intro i n hn
    exact hrank i n hn
  · exact finalComp_buffer_Qt h x σs

end ExtSim

/-! ## Run-level induction -/

/-- **The simulation propagates along the run** whenever the one-step
transition property is available at every time. -/
theorem extSim_mRun [Fintype Q] [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hstep : ∀ n, ExtSim nba
        (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n) →
      ExtSim nba
        (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w (n + 1))
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w (n + 1))) :
    ∀ n, ExtSim nba
      (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
      (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n)
  | 0 => ExtSim.init
  | n + 1 => hstep n (extSim_mRun nba σs w hstep n)


/-- Bundle of the transferred `hzero_red` obligation, in exactly the shape used
by `pluginDPA_rejecting_language_of_covers`. -/
theorem hzero_red_all_of_extSim [Fintype Q] [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hsim : ∀ n, ExtSim nba
      (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
      (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n))
    (hpos : ∀ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
      ∀ᶠ n in atTop,
        0 < (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
          w n).stepPool + (i : ℕ))
    (hzero_ext : ∀ j : Fin (extSetup (Q := Q) (Symbol := Symbol) nba).m,
      (∃ᶠ n in atTop, 0 ∈ (mPruneOf nba
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec j).green) →
      ∀ᶠ n in atTop, 0 ∉ (mPruneOf nba
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec j).red) :
    ∀ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
      (∃ᶠ n in atTop, 0 ∈ (mPruneOf nba
        (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec i).green) →
      ∀ᶠ n in atTop, 0 ∉ (mPruneOf nba
        (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec i).red :=
  fun i => hzero_red_of_extSim nba σs w hsim hpos hzero_ext i

/-- **Capstone:** the active `hzero_red` obligation follows from the extended
`hzero_red` obligation, eventual positivity of the active fresh last ranks, and
the (still to be discharged) one-step simulation property.  The latter is the
exact interface exposed by `extSim_transition_of_finalComp`; see the module
docstring for why it cannot be derived from `ExtSim` alone. -/
theorem hzero_red_of_extSim_of_step [Fintype Q] [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hstep : ∀ n, ExtSim nba
        (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n) →
      ExtSim nba
        (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w (n + 1))
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w (n + 1)))
    (hpos : ∀ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
      ∀ᶠ n in atTop,
        0 < (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
          w n).stepPool + (i : ℕ))
    (hzero_ext : ∀ j : Fin (extSetup (Q := Q) (Symbol := Symbol) nba).m,
      (∃ᶠ n in atTop, 0 ∈ (mPruneOf nba
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec j).green) →
      ∀ᶠ n in atTop, 0 ∉ (mPruneOf nba
        (mRun nba σs dec (mInit nba (extSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec j).red) :
    ∀ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
      (∃ᶠ n in atTop, 0 ∈ (mPruneOf nba
        (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec i).green) →
      ∀ᶠ n in atTop, 0 ∉ (mPruneOf nba
        (mRun nba σs dec (mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec i).red :=
  hzero_red_all_of_extSim nba σs w (extSim_mRun nba σs w hstep) hpos hzero_ext

end LeanNbadet.Determinize
