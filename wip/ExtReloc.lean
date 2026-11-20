/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ExtBits

/-!
# Transporting relocated zero-bit signals from the extended setup

The extended setup `extSetup nba` keeps the active SCC tuples first and adds
one final tuple holding all rejecting states.  `extMapState` embeds an active
macro-state into it, padding the shared rank pool by one rank and moving the
active buffer into the final tuple.

This file proves that, tuple by tuple, the active part of the extended setup
behaves exactly like the active setup:

* `step_castLE_sets` / `step_castLE_zeroBits_sdiff`: `MComponent.step` does
  not change the child sets under `MComponent.castLE`, and removing the same
  relocation wall from corresponding step entries preserves the `zeroBit`
  coding.
* `extMapState_Wall` / `extMapState_Snew`: the relocation wall and the fresh
  rightmost set of an active tuple agree between the two setups.  This is a
  full set equality, not only a zero-bit equality.
* `extMapState_mReloc_toPreSlice_zeroBits`: the zero-bit coding of the
  relocated active tuple is the same, under the non-degeneracy hypothesis
  `0 < s.stepPool + i`.

The extended buffer is empty and the final tuple is responsible for all
rejecting states, so its step image minus the rejecting states is exactly the
active buffer image restricted to the active responsibilities (`U`).

## The degenerate fresh-rank case

`extMapState_mReloc_toPreSlice_zeroBits` genuinely needs `0 < s.stepPool + i`.
The prefix of the relocated pre-slice (the kept step sets) has the same
`zeroBit` coding unconditionally
(`extMapState_mStep_active_sdiff_zeroBits`).  The only obstruction is the
fresh last rank `mStep.poolSize + i` attached to `Snew`:

* in the extended setup that rank is at least `2`, because the pool grew by
  the extra rank `s.poolSize` and by the buffer component's arity
  (`mStep_ext_freshRank_pos`);
* in the active setup the rank is `s.stepPool + i`, which is `0` exactly in
  the degenerate case `i = 0` and `s.stepPool = 0`.

Hence when `s.stepPool + i = 0` the last entry's rank-`0` bit is `true` on the
active side and `false` on the extended side, so the two lists cannot agree;
this is recorded precisely in the docstring of the main lemma and in
`mStep_ext_freshRank_pos`.  No hypothesis on `Snew` repairs the difference.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open MacroState

variable {Q Symbol : Type*}

/-! ## `step` under `MComponent.castLE` -/

/-- Casting a component to a larger shared pool does not change the child sets
produced by `step`: `leftChild`/`rightChild` only inspect the sets. -/
lemma step_castLE_sets (nba : NA.Buchi Q Symbol) {pool pool' : ℕ}
    (c : MComponent Q pool) (hle : pool ≤ pool') (x : Symbol)
    (off off' poolSize poolSize' : ℕ)
    (h1 : pool + off + c.arity ≤ poolSize)
    (h2 : pool' + off' + (MComponent.castLE hle c).arity ≤ poolSize')
    (j : Fin (c.arity * 2)) :
    (MComponent.step nba (MComponent.castLE hle c) x off' poolSize' h2).sets j =
      (MComponent.step nba c x off poolSize h1).sets j := by
  change (MComponent.castLE hle c).stepSet nba x j = c.stepSet nba x j
  simp only [MComponent.stepSet, MComponent.castLE_stepSplit,
    MComponent.castLE_leftChild, MComponent.castLE_rightChild]

/-- Removing corresponding relocation walls from corresponding `step` entries
preserves the zero-bit coding, for either side of a `MComponent.castLE`.  The
child sets agree (`step_castLE_sets`), the walls agree by hypothesis, and the
rank-`0` bits agree by `step_castLE_zeroBits_eq`. -/
lemma step_castLE_zeroBits_sdiff [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (nba : NA.Buchi Q Symbol) {pool pool' : ℕ}
    (c : MComponent Q pool) (hle : pool ≤ pool') (x : Symbol)
    (off off' poolSize poolSize' : ℕ)
    (h1 : pool + off + c.arity ≤ poolSize)
    (h2 : pool' + off' + (MComponent.castLE hle c).arity ≤ poolSize')
    (W W' : Set Q) (hW : W' = W) :
    (MComponent.step nba (MComponent.castLE hle c) x off' poolSize' h2).toPreSlice.map
        (fun e => zeroBit (Q := Q) ⟨e.s \ W', e.r⟩) =
      (MComponent.step nba c x off poolSize h1).toPreSlice.map
        (fun e => zeroBit (Q := Q) ⟨e.s \ W, e.r⟩) := by
  classical
  have hbits := step_castLE_zeroBits_eq (Q := Q) (Symbol := Symbol) nba c hle x
    off off' poolSize poolSize' h1 h2
  simp only [MComponent.toPreSlice, List.map_ofFn, Function.comp_def] at hbits
  have hfun := List.ofFn_inj.mp hbits
  simp only [MComponent.toPreSlice, List.map_ofFn, Function.comp_def]
  apply List.ofFn_inj.mpr
  funext j
  have hset := step_castLE_sets (Q := Q) (Symbol := Symbol) nba c hle x
    off off' poolSize poolSize' h1 h2 j
  have hz : decide
        (((MComponent.step nba (MComponent.castLE hle c) x off' poolSize' h2).rank j).val = 0)
      = decide (((MComponent.step nba c x off poolSize h1).rank j).val = 0) := by
    simpa only [zeroBit] using congrArg Prod.snd (congrFun hfun j)
  simp only [zeroBit, hset, hW, hz]

/-! ## Index embedding at the canonical `Fin` types -/

/-- The embedding of active tuple indices into the extended setup, stated at
the canonical index type `Fin (extSetup nba).m`.  It is definitionally the
same embedding as `extActiveIndex`, but its type is syntactically the one
expected by `(extSetup nba).comps`, which keeps tactic rewrites well typed. -/
noncomputable def extIdx [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    Fin (extSetup nba).m :=
  ⟨i.val, by
    have h := i.isLt
    change i.val < activeCount (Q := Q) (Symbol := Symbol) nba at h
    change i.val < activeCount (Q := Q) (Symbol := Symbol) nba + 1
    omega⟩

@[simp] lemma extIdx_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    (extIdx nba i).val = i.val := rfl

/-! ## Components of `extMapState` -/

/-- The active component of `extMapState` is the original component cast into
the enlarged rank pool. -/
lemma extMapState_comps_active [Fintype Q] (nba : NA.Buchi Q Symbol)
    {s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)}
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    (extMapState nba s).comps (extIdx nba i)
      = MComponent.castLE (Nat.le_succ s.poolSize) (s.comps i) := by
  change extMapComp nba s (extIdx nba i) = _
  have hi : i.val < activeCount (Q := Q) (Symbol := Symbol) nba := i.isLt
  rw [extMapComp_of_lt (s := s) nba (extIdx nba i) (by simpa [extIdx] using hi)]
  rfl

/-- The final component of `extMapState` is the single buffer component. -/
lemma extMapState_comps_buffer [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) :
    (extMapState nba s).comps (extBufferIndex nba) = extMapBufferComp nba s := by
  change extMapComp nba s (extBufferIndex nba) = _
  exact extMapComp_of_ge (s := s) nba (extBufferIndex nba) (by simp [extBufferIndex])

/-! ## Zero-bit step equality for active tuples -/

/-- **A (canonical indices).** The zero-bit coding of the stepped active
component is the same in the extended setup as in the active setup: the
extended component is a `castLE` of the active one, so
`step_castLE_zeroBits_eq` applies. -/
lemma extMapState_step_active_zeroBits_m [Fintype Q]
    [dec : ∀ t : Set Q, Decidable t.Nonempty] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (hA : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool)
    (hE : (extMapState nba s).poolSize
        + (extMapState nba s).offset (extIdx nba i)
        + ((extMapState nba s).comps (extIdx nba i)).arity
      ≤ (extMapState nba s).stepPool) :
    (MComponent.step nba ((extMapState nba s).comps (extIdx nba i)) x
        ((extMapState nba s).offset (extIdx nba i)) (extMapState nba s).stepPool
        hE).toPreSlice.map (zeroBit (Q := Q)) =
      (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hA).toPreSlice.map
        (zeroBit (Q := Q)) := by
  have hle : s.poolSize ≤ (extMapState nba s).poolSize := Nat.le_succ s.poolSize
  revert hE
  simp only [extMapState_comps_active (s := s) nba i]
  intro hE
  exact step_castLE_zeroBits_eq (Q := Q) (Symbol := Symbol) nba (s.comps i) hle x
    (s.offset i) ((extMapState nba s).offset (extIdx nba i)) s.stepPool
    (extMapState nba s).stepPool hA hE

/-- **A.** The zero-bit coding of the stepped active component is the same in
the extended setup as in the active setup, stated with the `activeCount` /
`extActiveIndex` interface. -/
lemma extMapState_step_active_zeroBits [Fintype Q]
    [dec : ∀ t : Set Q, Decidable t.Nonempty] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeCount (Q := Q) (Symbol := Symbol) nba))
    (hA : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool)
    (hE : (extMapState nba s).poolSize
        + (extMapState nba s).offset (extActiveIndex nba i)
        + ((extMapState nba s).comps (extActiveIndex nba i)).arity
      ≤ (extMapState nba s).stepPool) :
    (MComponent.step nba ((extMapState nba s).comps (extActiveIndex nba i)) x
        ((extMapState nba s).offset (extActiveIndex nba i)) (extMapState nba s).stepPool
        hE).toPreSlice.map (zeroBit (Q := Q)) =
      (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hA).toPreSlice.map
        (zeroBit (Q := Q)) := by
  exact extMapState_step_active_zeroBits_m nba s x ⟨i.val, i.isLt⟩ hA hE

/-! ## Tracked sets and walls of the active tuples -/

/-- The stepped active tuple tracks the same states in the extended setup as
in the active setup: both are the successor image of the same tracked set. -/
lemma extMapState_mStep_active_Qt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    ((mStep nba (extMapState nba s) x).comps (extIdx nba i)).Qt
      = ((mStep nba s x).comps i).Qt := by
  change (MComponent.step nba ((extMapState nba s).comps (extIdx nba i)) x
      ((extMapState nba s).offset (extIdx nba i)) (extMapState nba s).stepPool _).Qt
    = (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool _).Qt
  rw [MComponent.step_Qt, MComponent.step_Qt]
  congr 1
  change (extMapComp nba s (extIdx nba i)).Qt = (s.comps i).Qt
  have hi : i.val < activeCount (Q := Q) (Symbol := Symbol) nba := i.isLt
  rw [extMapComp_of_lt (s := s) nba (extIdx nba i) (by simpa [extIdx] using hi)]
  rfl

/-- The stepped final (buffer) tuple of the extended setup tracks exactly the
active buffer's successor image. -/
lemma extMapState_mStep_buffer_Qt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) :
    ((mStep nba (extMapState nba s) x).comps (extBufferIndex nba)).Qt
      = nba.setImage s.buffer x := by
  change (MComponent.step nba ((extMapState nba s).comps (extBufferIndex nba)) x
      ((extMapState nba s).offset (extBufferIndex nba)) (extMapState nba s).stepPool _).Qt
    = nba.setImage s.buffer x
  rw [MComponent.step_Qt]
  congr 1
  change (extMapComp nba s (extBufferIndex nba)).Qt = s.buffer
  rw [extMapComp_of_ge (s := s) nba (extBufferIndex nba) (by simp [extBufferIndex]),
    extMapBufferComp_Qt]

/-- The active responsibility of the embedded index is the original one. -/
lemma extSetup_prt_extIdx [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    (extSetup nba).prt (extIdx nba i) = (activeSCCSetup nba).prt i := by
  have hi' : i.val < activeCount (Q := Q) (Symbol := Symbol) nba := i.isLt
  have hi : (extIdx nba i).val < activeCount (Q := Q) (Symbol := Symbol) nba := by
    simpa [extIdx] using hi'
  simpa using extSetup_prt_of_lt (Q := Q) (Symbol := Symbol) nba (extIdx nba i) hi

/-- The wrongly-placed set `Wᵢ` of an active tuple is the same in both
setups. -/
lemma extMapState_Wi [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    Relocate.Wi (extSetup nba) (mStep nba (extMapState nba s) x).comps (extIdx nba i)
      = Relocate.Wi (activeSCCSetup nba) (mStep nba s x).comps i := by
  unfold Relocate.Wi
  rw [extMapState_mStep_active_Qt nba s x i, extSetup_prt_extIdx nba i]

/-- Splitting a union over the extended index type `Fin (extSetup nba).m` into
the active indices and the final buffer index. -/
lemma extReloc_iUnion_extSetup {α : Type*} [Fintype Q] (nba : NA.Buchi Q Symbol)
    {f : Fin (extSetup nba).m → Set α} :
    (⋃ j, f j) = (⋃ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
        f (extIdx nba i)) ∪ f (extBufferIndex nba) := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j.val < (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m
    · exact Or.inl ⟨⟨j.val, h⟩, hj⟩
    · have hm : (extSetup nba).m
          = (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m + 1 := rfl
      have hjval : j.val = (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m := by
        have := j.isLt
        omega
      have hjeq : j = extBufferIndex nba := Fin.ext (by rw [hjval]; rfl)
      rw [← hjeq]
      exact Or.inr hj
  · rintro (⟨i, hi⟩ | hi)
    · exact ⟨extIdx nba i, hi⟩
    · exact ⟨extBufferIndex nba, hi⟩

/-- **B.** The relocation wall of the extended setup equals the wall of the
active setup.  The extended buffer is empty, so `W₀ = ∅` there; the final
buffer tuple contributes `nba.setImage s.buffer x \ rejectingStates nba`,
which is exactly the active `W₀ = nba.setImage s.buffer x ∩ U` because
`U` is the complement of the rejecting states.  The active `Wᵢ` agree by
`extMapState_Wi`. -/
lemma extMapState_Wall [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) (x : Symbol) :
    Relocate.Wall (extSetup nba) (mStep nba (extMapState nba s) x).comps
        (mStep nba (extMapState nba s) x).buffer
      = Relocate.Wall (activeSCCSetup nba) (mStep nba s x).comps
          (mStep nba s x).buffer := by
  classical
  have hbufE : (mStep nba (extMapState nba s) x).buffer = ∅ := by
    change nba.setImage (extMapState nba s).buffer x = ∅
    rw [show (extMapState nba s).buffer = ∅ from rfl]
    simp only [LTS.setImage_empty]
  have hW0E : Relocate.W0 (extSetup nba) (mStep nba (extMapState nba s) x).buffer = ∅ := by
    unfold Relocate.W0
    rw [hbufE, Set.empty_inter]
  have hU : Relocate.U (activeSCCSetup nba) = (rejectingStates nba)ᶜ := by
    unfold Relocate.U
    rw [activeSCCSetup_prt_union]
    rfl
  have hW0A : Relocate.W0 (activeSCCSetup nba) (mStep nba s x).buffer
      = nba.setImage s.buffer x \ rejectingStates nba := by
    unfold Relocate.W0
    rw [hU]
    rfl
  have hWiE : ∀ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
      Relocate.Wi (extSetup nba) (mStep nba (extMapState nba s) x).comps (extIdx nba i)
        = Relocate.Wi (activeSCCSetup nba) (mStep nba s x).comps i :=
    fun i => extMapState_Wi nba s x i
  have hWiBuf : Relocate.Wi (extSetup nba) (mStep nba (extMapState nba s) x).comps
        (extBufferIndex nba) = nba.setImage s.buffer x \ rejectingStates nba := by
    unfold Relocate.Wi
    rw [extMapState_mStep_buffer_Qt, extSetup_buffer_prt]
  unfold Relocate.Wall
  rw [hW0E, Set.empty_union, hW0A]
  rw [extReloc_iUnion_extSetup (nba := nba)
    (f := fun j => Relocate.Wi (extSetup nba) (mStep nba (extMapState nba s) x).comps j)]
  rw [show (⋃ i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m,
        Relocate.Wi (extSetup nba) (mStep nba (extMapState nba s) x).comps (extIdx nba i))
      = (⋃ i, Relocate.Wi (activeSCCSetup nba) (mStep nba s x).comps i) from
    Set.iUnion_congr (fun i => hWiE i)]
  rw [hWiBuf]
  exact Set.union_comm _ _

/-- **C (canonical indices).** The fresh rightmost set `Snew` of an active
tuple is the same in both setups.  This uses the full wall equality, the
equality of the tuple responsibility, and the equality of the tracked sets. -/
lemma extMapState_Snew_m [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    Relocate.Snew (extSetup nba) (mStep nba (extMapState nba s) x).comps
        (mStep nba (extMapState nba s) x).buffer (extIdx nba i)
      = Relocate.Snew (activeSCCSetup nba) (mStep nba s x).comps
          (mStep nba s x).buffer i := by
  unfold Relocate.Snew
  rw [extMapState_Wall nba s x, extSetup_prt_extIdx nba i,
    extMapState_mStep_active_Qt nba s x i]

/-- **C.** The fresh rightmost set `Snew` of an active tuple is the same in
both setups, stated with the `activeCount` / `extActiveIndex` interface. -/
lemma extMapState_Snew [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeCount (Q := Q) (Symbol := Symbol) nba)) :
    Relocate.Snew (extSetup nba) (mStep nba (extMapState nba s) x).comps
        (mStep nba (extMapState nba s) x).buffer (extActiveIndex nba i)
      = Relocate.Snew (activeSCCSetup nba) (mStep nba s x).comps
          (mStep nba s x).buffer i := by
  exact extMapState_Snew_m nba s x ⟨i.val, i.isLt⟩

/-! ## From the step component to `MComponent.step` -/

/-- The active `mStep` component is the plain `MComponent.step`. -/
lemma mStep_comp_active [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (hA : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool) :
    (mStep nba s x).comps i
      = MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hA := rfl

/-- The extended `mStep` component of an active tuple is the `castLE` step
with the enlarged pool and the corresponding offset. -/
lemma extMapState_mStep_comp_active [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (hE : (extMapState nba s).poolSize + (extMapState nba s).offset (extIdx nba i)
        + (MComponent.castLE (Nat.le_succ s.poolSize) (s.comps i)).arity
        ≤ (extMapState nba s).stepPool) :
    (mStep nba (extMapState nba s) x).comps (extIdx nba i)
      = MComponent.step nba (MComponent.castLE (Nat.le_succ s.poolSize) (s.comps i)) x
          ((extMapState nba s).offset (extIdx nba i)) (extMapState nba s).stepPool hE := by
  change MComponent.step nba ((extMapState nba s).comps (extIdx nba i)) x
      ((extMapState nba s).offset (extIdx nba i)) (extMapState nba s).stepPool _ = _
  simp only [extMapState_comps_active (s := s) nba i]
  rfl

/-- The kept (relocated) step sets of an active tuple have the same zero-bit
coding in both setups.  The walls agree by `extMapState_Wi`, and the step
entries are transported by `step_castLE_zeroBits_sdiff`. -/
lemma extMapState_mStep_active_sdiff_zeroBits [Fintype Q]
    [dec : ∀ t : Set Q, Decidable t.Nonempty] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    (((mStep nba (extMapState nba s) x).comps (extIdx nba i)).toPreSlice.map
        (fun e => zeroBit (Q := Q) ⟨e.s \ Relocate.Wi (extSetup nba)
          (mStep nba (extMapState nba s) x).comps (extIdx nba i), e.r⟩))
      = (((mStep nba s x).comps i).toPreSlice.map
        (fun e => zeroBit (Q := Q) ⟨e.s \ Relocate.Wi (activeSCCSetup nba)
          (mStep nba s x).comps i, e.r⟩)) := by
  classical
  have hA : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    simp only [MacroState.stepPool]
    omega
  have hE : (extMapState nba s).poolSize + (extMapState nba s).offset (extIdx nba i)
      + (MComponent.castLE (Nat.le_succ s.poolSize) (s.comps i)).arity
      ≤ (extMapState nba s).stepPool := by
    have h1 := (extMapState nba s).offset_add_arity_le_total (extIdx nba i)
    have h2 : ((extMapState nba s).comps (extIdx nba i)).arity
        = (MComponent.castLE (Nat.le_succ s.poolSize) (s.comps i)).arity := by
      rw [extMapState_comps_active (s := s) nba i]
    rw [h2] at h1
    simp only [MacroState.stepPool]
    omega
  simp only [extMapState_mStep_comp_active nba s x i hE, mStep_comp_active nba s x i hA]
  exact step_castLE_zeroBits_sdiff (Q := Q) (Symbol := Symbol) nba (s.comps i)
    (Nat.le_succ s.poolSize) x (s.offset i) ((extMapState nba s).offset (extIdx nba i))
    s.stepPool (extMapState nba s).stepPool hA hE _ _
    (extMapState_Wi nba s x i)

/-! ## The fresh last rank -/

/-- The fresh last rank of the extended setup is always positive: the rank
pool grew by the original `poolSize` and by the buffer component's arity. -/
lemma mStep_ext_freshRank_pos [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    0 < (mStep nba (extMapState nba s) x).poolSize + (extIdx nba i : ℕ) := by
  have hp : 0 < (mStep nba (extMapState nba s) x).poolSize := by
    change 0 < (extMapState nba s).stepPool
    change 0 < (extMapState nba s).poolSize + (extMapState nba s).totalArity
    change 0 < s.poolSize + 1 + (extMapState nba s).totalArity
    omega
  omega

/-! ## Relocated pre-slices -/

/-- **D (canonical indices).** The relocated pre-slice of an active tuple has
the same zero-bit coding in the extended setup as in the active setup, provided
the active fresh last rank `s.stepPool + i` is positive.  The kept part is
`extMapState_mStep_active_sdiff_zeroBits`; the last entries agree by
`extMapState_Snew_m`, and `hpos` makes the rank-`0` bits of their fresh last
ranks both `false`. -/
lemma extMapState_mReloc_toPreSlice_zeroBits_m [Fintype Q]
    [dec : ∀ t : Set Q, Decidable t.Nonempty] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m)
    (hpos : 0 < s.stepPool + (i : ℕ)) :
    ((mReloc nba s x).comps i).toPreSlice.map (zeroBit (Q := Q)) =
      ((mReloc nba (extMapState nba s) x).comps (extIdx nba i)).toPreSlice.map
        (zeroBit (Q := Q)) := by
  classical
  rw [mReloc_toPreSlice nba s x i,
      mReloc_toPreSlice nba (extMapState nba s) x (extIdx nba i)]
  rw [List.map_append, List.map_append, List.map_map, List.map_map]
  congr 1
  · exact (extMapState_mStep_active_sdiff_zeroBits nba s x i).symm
  · simp only [List.map_cons, List.map_nil]
    rw [List.singleton_inj]
    have hS := extMapState_Snew_m nba s x i
    change Relocate.Snew (extSetup nba) (mStep nba (extMapState nba s) x).comps
        (nba.setImage (extMapState nba s).buffer x) (extIdx nba i)
      = Relocate.Snew (activeSCCSetup nba) (mStep nba s x).comps
          (nba.setImage s.buffer x) i at hS
    rw [hS]
    have hzA : ¬ ((mStep nba s x).poolSize + (i : ℕ) = 0) := by
      change ¬ (s.stepPool + (i : ℕ) = 0)
      omega
    have hzE : ¬ ((mStep nba (extMapState nba s) x).poolSize
        + (extIdx nba i : ℕ) = 0) := by
      have hp := mStep_ext_freshRank_pos nba s x i
      omega
    simp only [zeroBit, hzA, hzE]

/-- **D.** The relocated active tuple has the same `zeroBit` pre-slice in the
extended setup as in the active setup, under the non-degeneracy hypothesis
`0 < s.stepPool + i`.

The hypothesis cannot be dropped: if `s.stepPool + i = 0`, then `i = 0` and
`s.stepPool = 0`, so the active fresh last rank is `0` while the extended one
is positive (`mStep_ext_freshRank_pos`).  The two last entries then differ in
their rank-`0` bit (and no choice of `Snew` changes that), while the kept
prefix still agrees by `extMapState_mStep_active_sdiff_zeroBits`. -/
lemma extMapState_mReloc_toPreSlice_zeroBits [Fintype Q]
    [dec : ∀ t : Set Q, Decidable t.Nonempty] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeCount (Q := Q) (Symbol := Symbol) nba))
    (hpos : 0 < s.stepPool + (i : ℕ)) :
    ((mReloc nba s x).comps i).toPreSlice.map (zeroBit (Q := Q)) =
      ((mReloc nba (extMapState nba s) x).comps (extActiveIndex nba i)).toPreSlice.map
        (zeroBit (Q := Q)) := by
  exact extMapState_mReloc_toPreSlice_zeroBits_m nba s x ⟨i.val, i.isLt⟩ hpos

/-- Corollary of the relocated zero-bit equality for a nonempty active rank
pool (the usual reachable-macro-state invariant): then `s.stepPool` is
positive, so the fresh last rank of every active tuple is positive as well. -/
lemma extMapState_mReloc_toPreSlice_zeroBits_of_poolSize_pos [Fintype Q]
    [dec : ∀ t : Set Q, Decidable t.Nonempty] (nba : NA.Buchi Q Symbol)
    (s : MacroState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba))
    (x : Symbol) (i : Fin (activeCount (Q := Q) (Symbol := Symbol) nba))
    (hpool : 0 < s.poolSize) :
    ((mReloc nba s x).comps i).toPreSlice.map (zeroBit (Q := Q)) =
      ((mReloc nba (extMapState nba s) x).comps (extActiveIndex nba i)).toPreSlice.map
        (zeroBit (Q := Q)) := by
  apply extMapState_mReloc_toPreSlice_zeroBits nba s x i
  change 0 < s.poolSize + s.totalArity + (i : ℕ)
  omega

end LeanNbadet.Determinize
