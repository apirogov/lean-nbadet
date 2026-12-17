/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition.Core

/-!
# Modular single-tuple bridge

Pruning a trailing empty set and the brick-by-brick correspondence showing that
the one-tuple modular transition reproduces the base pipeline.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

/-! ## Pruning a trailing empty set (single bridge)

`relocate` appends one empty set with a rank above all others (brick 2).  This
section computes `prune` on such a list: the sliced sets and the green signal
are unchanged (the extra empty only adds its rank to `red`), and the dominating
rank is unchanged whenever the input had a genuine event (`A ≠ ∅`).  In the
`A = ∅` regime the extra empty turns the `2|Q|+1` sentinel into `e.r`, an odd
priority above every genuine rank — the same role as the sentinel convention. -/

/-- Inserting a larger element directly after the head does not change
    `List.minD` (the head stays the minimum). -/
lemma List.minD_cons_cons_eq (d r h : ℕ) (ts : List ℕ) (hlt : h < r) :
    List.minD d (h :: r :: ts) = List.minD d (h :: ts) := by
  rw [show List.minD d (h :: r :: ts) =
      ts.foldl (fun a b => if a ≤ b then a else b) (if h ≤ r then h else r) from rfl,
    ite_eq_left (Nat.le_of_lt hlt)]
  rfl

/-- **Walking `ps ++ [e]` with an empty `e`**: the slice is unchanged, and the
    two accumulator lists gain exactly `e.r` (membership), provided `e.r` is
    larger than every relevant rank. -/
lemma pruneWalk_append_empty (ps : PreSlice Q) (e : PreEntry Q) (he : ¬ e.s.Nonempty)
    (held : Option (PreEntry Q)) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hheld : ∀ h, held = some h → h.r < e.r)
    (hps : ∀ e' ∈ ps, e'.r < e.r)
    (htrail : ∀ t ∈ trailing, t < e.r) :
    (pruneWalk (ps ++ [e]) held trailing acc).sliceRev
        = (pruneWalk ps held trailing acc).sliceRev ∧
    (∀ x, x ∈ (pruneWalk (ps ++ [e]) held trailing acc).ranksAtEmpty ↔
        x ∈ (pruneWalk ps held trailing acc).ranksAtEmpty ∨ x = e.r) ∧
    (∀ x, x ∈ (pruneWalk (ps ++ [e]) held trailing acc).imgAlphaHat ↔
        x ∈ (pruneWalk ps held trailing acc).imgAlphaHat ∨ x = e.r) := by
  revert hheld hps htrail held trailing acc
  induction ps with
  | nil =>
    intro held trailing acc hheld hps htrail
    cases held with
    | none =>
      simp only [List.nil_append, pruneWalk, ite_eq_right he]
      refine ⟨trivial, ?_, ?_⟩ <;>
        · intro x
          simp only [List.mem_cons]
          tauto
    | some h =>
      have hlt : h.r < e.r := hheld h rfl
      simp only [List.nil_append, pruneWalk, ite_eq_right he]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.minD_cons_cons_eq h.r e.r h.r trailing hlt]
      · intro x
        simp only [List.mem_cons]
        tauto
      · intro x
        simp only [List.mem_cons]
        tauto
  | cons p rest ih =>
    intro held trailing acc hheld hps htrail
    have hp_lt : p.r < e.r := hps p List.mem_cons_self
    have hps_rest : ∀ e' ∈ rest, e'.r < e.r :=
      fun e' he' => hps e' (List.mem_cons_of_mem p he')
    by_cases hpne : p.s.Nonempty
    · cases held with
      | none =>
        simp only [List.cons_append, pruneWalk, ite_eq_left hpne]
        exact ih (some p) [] { acc with imgAlphaHat := p.r :: acc.imgAlphaHat }
          (fun h hh => by cases hh; exact hp_lt) hps_rest (by intro t ht; simp at ht)
      | some h =>
        simp only [List.cons_append, pruneWalk, ite_eq_left hpne]
        exact ih (some p) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := p.r :: acc.imgAlphaHat }
          (fun h' hh => by cases hh; exact hp_lt) hps_rest (by intro t ht; simp at ht)
    · simp only [List.cons_append, pruneWalk, ite_eq_right hpne]
      exact ih held (p.r :: trailing)
        { acc with ranksAtEmpty := p.r :: acc.ranksAtEmpty,
                   imgAlphaHat := p.r :: acc.imgAlphaHat }
        hheld hps_rest (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hp_lt
          · exact htrail t ht')

/-- Ranks of a pruned slice stay below any bound valid for the input. -/
lemma prune_slice_ranks_lt (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r) :
    ∀ x ∈ (prune ps).slice.map (·.r), x < r := by
  intro x hx
  have hx' := prune_slice_ranks_subset ps x hx
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hx'
  rw [← hxe]
  exact hbig e he

/-- **`prune` of `ps ++ [e]` for a trailing empty `e`**: sliced sets and the
    green signal are unchanged. -/
lemma prune_snoc_empty_slice_green (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r) :
    (prune (ps ++ [⟨∅, r⟩])).slice = (prune ps).slice ∧
    (prune (ps ++ [⟨∅, r⟩])).green = (prune ps).green := by
  obtain ⟨hsl, hRA, _⟩ := pruneWalk_append_empty ps (⟨∅, r⟩ : PreEntry Q) (by simp)
    none [] ⟨[], [], []⟩
    (by intro h hh; cases hh)
    hbig
    (by intro t ht; simp at ht)
  have hslmap : ((prune (ps ++ [⟨∅, r⟩])).slice.map (·.r)) =
      ((prune ps).slice.map (·.r)) := by
    rw [prune_slice, prune_slice, hsl]
  refine ⟨?_, ?_⟩
  · rw [prune_slice, prune_slice, hsl]
  · ext n
    rw [prune_green, prune_green, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hslmap,
      List.mem_filter, List.mem_filter]
    constructor
    · rintro ⟨hmem, hpred⟩
      refine ⟨hmem, ?_⟩
      have hn : n ∈ (pruneWalk (ps ++ [⟨∅, r⟩]) none [] ⟨[], [], []⟩).ranksAtEmpty :=
        of_decide_eq_true hpred
      rw [hRA n] at hn
      rcases hn with hn | heq
      · exact decide_eq_true hn
      · exfalso
        change n = r at heq
        have hlt := prune_slice_ranks_lt ps r hbig n hmem
        omega
    · rintro ⟨hmem, hpred⟩
      refine ⟨hmem, ?_⟩
      have hn : n ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
        of_decide_eq_true hpred
      exact decide_eq_true ((hRA n).mpr (Or.inl hn))

/-- Every rank in `imgAlphaHat` was either already there or occurs in the
    input (`pruneWalk` only records input ranks). -/
lemma pruneWalk_imgAlphaHat_subset (ps : PreSlice Q) (held : Option (PreEntry Q))
    (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ x ∈ (pruneWalk ps held trailing acc).imgAlphaHat,
      x ∈ acc.imgAlphaHat ∨ x ∈ ps.map (·.r) := by
  induction ps generalizing held trailing acc with
  | nil =>
    intro x hx
    cases held with
    | none => exact Or.inl (by simpa [pruneWalk] using hx)
    | some e => exact Or.inl (by simpa [pruneWalk] using hx)
  | cons e rest ih =>
    have key : ∀ {x : ℕ}, x ∈ e.r :: acc.imgAlphaHat ∨ x ∈ rest.map (·.r) →
        x ∈ acc.imgAlphaHat ∨ x ∈ (e :: rest).map (·.r) := by
      intro x h
      rcases h with h | h
      · rw [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr (List.mem_map.mpr ⟨e, List.mem_cons_self, rfl⟩)
        · exact Or.inl h
      · obtain ⟨e', he', hxe⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨e', List.mem_cons_of_mem e he', hxe⟩)
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        simp only [pruneWalk, ite_eq_left hne] at hx
        exact key (ih (some e) [] { acc with imgAlphaHat := e.r :: acc.imgAlphaHat } x hx)
      | some h =>
        simp only [pruneWalk, ite_eq_left hne] at hx
        exact key (ih (some e) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := e.r :: acc.imgAlphaHat } x hx)
    · simp only [pruneWalk, ite_eq_right hne] at hx
      exact key (ih held (e.r :: trailing)
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                   imgAlphaHat := e.r :: acc.imgAlphaHat } x hx)

/-- Membership in the red signal of `prune (ps ++ [⟨∅, r⟩])`: the old red
    ranks plus `r` itself. -/
lemma mem_pruneR_snoc_empty (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r) (x : ℕ) :
    x ∈ (prune (ps ++ [⟨∅, r⟩])).red ↔ x ∈ (prune ps).red ∨ x = r := by
  obtain ⟨hsl, _, hIA⟩ := pruneWalk_append_empty ps (⟨∅, r⟩ : PreEntry Q) (by simp)
    none [] ⟨[], [], []⟩
    (by intro h hh; cases hh)
    hbig
    (by intro t ht; simp at ht)
  have hslmap : ((prune (ps ++ [⟨∅, r⟩])).slice.map (·.r)) =
      ((prune ps).slice.map (·.r)) := by
    rw [prune_slice, prune_slice, hsl]
  have hlt : ∀ y ∈ (prune ps).slice.map (·.r), y < r := prune_slice_ranks_lt ps r hbig
  rw [prune_red, prune_red, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hslmap,
    List.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨hIAx, hnot⟩
    have hnot' : x ∉ (prune ps).slice.map (·.r) := of_decide_eq_true hnot
    rcases (hIA x).mp hIAx with hx | rfl
    · exact Or.inl ⟨hx, decide_eq_true hnot'⟩
    · exact Or.inr rfl
  · rintro (⟨hx, hnot⟩ | heq)
    · exact ⟨(hIA x).mpr (Or.inl hx), hnot⟩
    · refine ⟨(hIA x).mpr (Or.inr heq), decide_eq_true ?_⟩
      intro hc
      have hxr := hlt x hc
      omega

/-! ## The `MacroState.single` bridge

For the one-tuple setup (`MacroState.single`, `prt 0 = univ`, empty buffer) the
modular transition reproduces the basic pipeline
`step → prune → merge → normalize` (`macroTransition`).  This section proves
the correspondence brick by brick: first `MComponent.step` against the base
`step` (opt:216, det:389–400), then `relocate` (no-op here), then the
per-tuple pipeline against `prune`/`mergeSlice`/`normalize`. -/

variable {Symbol : Type*}

namespace MComponent

/-- `stepSplit` of the flat index `b.val + 2*m` is the pair `(m, b)`
    (`finProdFinEquiv` orders `Fin (n*2)` as pairs with the second component
    fastest). -/
lemma stepSplit_eq_prod (c : MComponent Q poolSize) (m : ℕ) (hm : m < c.arity)
    (b : Fin 2) :
    c.stepSplit ⟨b.val + 2 * m, by have hb := b.isLt; omega⟩ = (⟨m, hm⟩, b) := by
  have hfin : (⟨b.val + 2 * m, by have hb := b.isLt; omega⟩ : Fin (c.arity * 2)) =
      finProdFinEquiv (m := c.arity) (n := 2) (⟨m, hm⟩, b) := by
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [hfin]
  simp only [stepSplit]
  exact Equiv.symm_apply_apply _ _

/-- **Step bridge**: the list representation of `MComponent.step` applied to a
    `Component` is the base pipeline's `step` — same interleaved order, same
    children, same rank values (fresh `poolSize + i` for left children,
    inherited for right children). -/
lemma stepSplit_eq_of_val (c : MComponent Q poolSize) (j : Fin (c.arity * 2))
    (m : ℕ) (hm : m < c.arity) (b : Fin 2) (hv : j.val = b.val + 2 * m) :
    c.stepSplit j = (⟨m, hm⟩, b) := by
  have hj : j = ⟨b.val + 2 * m, by rw [← hv]; exact j.isLt⟩ := Fin.ext hv
  rw [hj, stepSplit_eq_prod]

/-- **Step bridge**: the list representation of `MComponent.step` applied to a
    `Component` is the base pipeline's `step` — same interleaved order, same
    children, same rank values (fresh `poolSize + i` for left children,
    inherited for right children). -/
lemma ofComponent_step_toPreSlice (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) (poolSize' : ℕ) (h : poolSize + 0 + c.arity ≤ poolSize') :
    (MComponent.step nba (MComponent.ofComponent c) x 0 poolSize' h).toPreSlice
      = LeanNbadet.Determinize.step nba c x := by
  apply List.ext_getElem
  · rw [MComponent.toPreSlice_length, step_length]
    change (MComponent.ofComponent c).arity * 2 = 2 * c.arity
    rw [MComponent.ofComponent_arity, Nat.mul_comm]
  · intro n h1 h2
    have hn : n < c.arity * 2 := by
      have h' := h1
      rw [MComponent.toPreSlice_length] at h'
      simp only [MComponent.step, MComponent.ofComponent] at h'
      exact h'
    have hlhs : ((MComponent.step nba (MComponent.ofComponent c) x 0
        poolSize' h).toPreSlice)[n]'h1 =
        (⟨(MComponent.ofComponent c).stepSet nba x ⟨n, hn⟩,
          ((MComponent.ofComponent c).stepRank 0 poolSize' h
            ⟨n, hn⟩).val⟩ : PreEntry Q) :=
      toPreSlice_getElem _ _ _
    rw [hlhs]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hn_eq : n = 2 * (n / 2) := by omega
      have hmm : n / 2 < c.arity := by omega
      have hget : (LeanNbadet.Determinize.step nba c x)[n]'h2 =
          (⟨LeanNbadet.Determinize.leftChild nba c ⟨n / 2, hmm⟩ x,
            poolSize + n / 2⟩ : PreEntry Q) := by
        have hbase := step_getElem?_leftChild nba c x ⟨n / 2, hmm⟩
        rw [show 2 * (⟨n / 2, hmm⟩ : Fin c.arity).val = n from hn_eq.symm] at hbase
        obtain ⟨_, hg⟩ := List.getElem?_eq_some_iff.mp hbase
        exact hg
      rw [hget]
      have hsplit : (MComponent.ofComponent c).stepSplit ⟨n, hn⟩ =
          (⟨n / 2, hmm⟩, (0 : Fin 2)) := by
        apply MComponent.stepSplit_eq_of_val (m := n / 2) (hm := hmm) (b := (0 : Fin 2))
        change n = 0 + 2 * (n / 2)
        omega
      have hpar : ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).2.val = 0 := by
        rw [hsplit]
        change ((0 : Fin 2).val = 0)
        decide
      have hs : (MComponent.ofComponent c).stepSet nba x ⟨n, hn⟩ =
          LeanNbadet.Determinize.leftChild nba c ⟨n / 2, hmm⟩ x := by
        rw [MComponent.stepSet_left _ _ _ hpar, hsplit]
        rfl
      have hr : ((MComponent.ofComponent c).stepRank 0 poolSize' h
          ⟨n, hn⟩).val = poolSize + n / 2 := by
        have hrank := congrArg Fin.val (MComponent.stepRank_left
          (c := MComponent.ofComponent c) (off := 0) (poolSize' := poolSize')
          (h := h) (hj := hpar))
        rw [hrank]
        change poolSize + 0 + ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).1.val
          = poolSize + n / 2
        rw [hsplit]
        rfl
      rw [hs, hr]
    · have hn_eq : n = 2 * (n / 2) + 1 := by omega
      have hmm : n / 2 < c.arity := by omega
      have hget : (LeanNbadet.Determinize.step nba c x)[n]'h2 =
          (⟨LeanNbadet.Determinize.rightChild nba c ⟨n / 2, hmm⟩ x,
            (c.rank ⟨n / 2, hmm⟩ : ℕ)⟩ : PreEntry Q) := by
        have hbase := step_getElem?_rightChild nba c x ⟨n / 2, hmm⟩
        rw [show 2 * (⟨n / 2, hmm⟩ : Fin c.arity).val + 1 = n from hn_eq.symm] at hbase
        obtain ⟨_, hg⟩ := List.getElem?_eq_some_iff.mp hbase
        exact hg
      rw [hget]
      have hsplit : (MComponent.ofComponent c).stepSplit ⟨n, hn⟩ =
          (⟨n / 2, hmm⟩, (1 : Fin 2)) := by
        apply MComponent.stepSplit_eq_of_val (m := n / 2) (hm := hmm) (b := (1 : Fin 2))
        change n = 1 + 2 * (n / 2)
        omega
      have hpar : ¬ ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).2.val = 0 := by
        rw [hsplit]
        change ¬ ((1 : Fin 2).val = 0)
        decide
      have hs : (MComponent.ofComponent c).stepSet nba x ⟨n, hn⟩ =
          LeanNbadet.Determinize.rightChild nba c ⟨n / 2, hmm⟩ x := by
        rw [MComponent.stepSet_right _ _ _ hpar, hsplit]
        rfl
      have hr : ((MComponent.ofComponent c).stepRank 0 poolSize' h
          ⟨n, hn⟩).val = (c.rank ⟨n / 2, hmm⟩ : ℕ) := by
        have hrank := congrArg Fin.val (MComponent.stepRank_right
          (c := MComponent.ofComponent c) (off := 0) (poolSize' := poolSize')
          (h := h) (hj := hpar))
        rw [hrank]
        change ((MComponent.ofComponent c).rank
          ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).1).val
          = (c.rank ⟨n / 2, hmm⟩ : ℕ)
        rw [hsplit]
        rfl
      rw [hs, hr]

end MComponent

namespace MacroState

/-- The single setup has one tuple, so `Fin σ.m` is inhabited. -/
instance single_neZero : NeZero (ModularSetup.single (Q := Q)).m :=
  ⟨by simp [ModularSetup.single]⟩

section SingleBridge

variable {Symbol : Type*} {poolSize : ℕ}

/-- The total arity of the single macro-state is its component's arity. -/
@[simp] lemma single_totalArity (c : Component Q poolSize) :
    (MacroState.single poolSize c).totalArity = c.arity := by
  simp [MacroState.totalArity, MacroState.single, ModularSetup.single]

/-- The step pool of the single macro-state is `poolSize + arity`. -/
@[simp] lemma single_stepPool (c : Component Q poolSize) :
    (MacroState.single poolSize c).stepPool = poolSize + c.arity := by
  rw [MacroState.stepPool, single_totalArity]
  rfl

/-- With `prt 0 = univ` there are no wrongly placed states. -/
@[simp] lemma single_Wi (t : StepState Q (ModularSetup.single (Q := Q)))
    (i : Fin (ModularSetup.single (Q := Q)).m) :
    Relocate.Wi (ModularSetup.single (Q := Q)) t.comps i = ∅ := by
  ext q
  simp [Relocate.Wi, ModularSetup.single]

/-- The single setup's buffer image is empty, so `Wall = ∅`. -/
lemma single_Wall (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    Relocate.Wall (ModularSetup.single (Q := Q))
      (mStep nba (MacroState.single poolSize c) x).comps
      (mStep nba (MacroState.single poolSize c) x).buffer = ∅ := by
  ext q
  simp [Relocate.Wall, Relocate.W0, Relocate.U, Relocate.Wi, ModularSetup.single,
    MacroState.single, MacroState.mStep, LTS.setImage_empty]

/-- The fresh rightmost set of the single setup is empty. -/
lemma single_Snew (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    Relocate.Snew (ModularSetup.single (Q := Q))
      (mStep nba (MacroState.single poolSize c) x).comps
      (mStep nba (MacroState.single poolSize c) x).buffer 0 = ∅ := by
  rw [Relocate.Snew, single_Wall, Set.empty_inter, Set.empty_sdiff]

/-- **Relocate bridge (general):** the relocated tuple's list is the stepped
    tuple's list with each set intersected away from `Wᵢ`, plus one trailing
    set `S_new` with fresh rank `t.poolSize + i`. -/
lemma relocatedComp_toPreSlice (t : StepState Q σ) (i : Fin σ.m) :
    (t.relocatedComp i).toPreSlice
      = (t.comps i).toPreSlice.map
          (fun e => (⟨e.s \ Relocate.Wi σ t.comps i, e.r⟩ : PreEntry Q))
        ++ [⟨Relocate.Snew σ t.comps t.buffer i, t.poolSize + i⟩] := by
  change List.ofFn (fun j : Fin ((t.comps i).arity + 1) =>
      (⟨(t.relocatedComp i).sets j, ((t.relocatedComp i).rank j).val⟩ : PreEntry Q)) = _
  rw [List.ofFn_succ', List.concat_eq_append, MComponent.toPreSlice, List.map_ofFn]
  congr 1
  · apply List.ofFn_inj.mpr
    funext j
    change (⟨t.relocatedSets i j.castSucc, (t.relocatedRank i j.castSucc).val⟩ : PreEntry Q)
      = (⟨(t.comps i).sets j \ Relocate.Wi σ t.comps i,
          ((t.comps i).rank j).val⟩ : PreEntry Q)
    rw [StepState.relocatedSets_castSucc, StepState.relocatedRank_castSucc]
    rfl
  · rw [List.singleton_inj]
    change (⟨t.relocatedSets i (Fin.last (t.comps i).arity),
        (t.relocatedRank i (Fin.last (t.comps i).arity)).val⟩ : PreEntry Q)
      = ⟨Relocate.Snew σ t.comps t.buffer i, t.poolSize + i⟩
    rw [StepState.relocatedSets_last, StepState.relocatedRank_last]

/-- **Relocate bridge for `mReloc`:** tuple `i`'s relocated list is the step
    output with `S_j ∩ prt i` sets plus the trailing `S_new`. -/
lemma mReloc_toPreSlice (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) :
    ((mReloc nba s x).comps i).toPreSlice
      = ((mStep nba s x).comps i).toPreSlice.map
          (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
        ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
            (mStep nba s x).poolSize + i⟩] := by
  unfold mReloc
  exact relocatedComp_toPreSlice (mStep nba s x) i

/-- **`pruneTuple` slice unfold:** tuple `i`'s pruned slice is the `prune` of the
    relocated list (step output with `\ Wᵢ` sets plus the trailing `S_new`). -/
lemma pruneTuple_slice_eq (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) :
    (pruneTuple nba s x dec i).slice
      = (prune (((mStep nba s x).comps i).toPreSlice.map
            (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
          ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
              (mStep nba s x).poolSize + i⟩]) (dec := dec)).slice := by
  unfold pruneTuple MComponent.mPrune
  rw [mReloc_toPreSlice]

/-- **Relocate is a no-op in the single setup** (except for the extra empty
    rightmost set with fresh rank `t.poolSize`): the list representation of the
    relocated component is the stepped list with one empty entry appended. -/
lemma relocatedComp_toPreSlice_single (t : StepState Q (ModularSetup.single (Q := Q)))
    (hnew : Relocate.Snew (ModularSetup.single (Q := Q)) t.comps t.buffer 0 = ∅) :
    (t.relocatedComp 0).toPreSlice = (t.comps 0).toPreSlice ++ [⟨∅, t.poolSize⟩] := by
  change List.ofFn (fun i : Fin ((t.comps 0).arity + 1) =>
      (⟨(t.relocatedComp 0).sets i, ((t.relocatedComp 0).rank i).val⟩ : PreEntry Q))
    = (t.comps 0).toPreSlice ++ [⟨∅, t.poolSize⟩]
  rw [List.ofFn_succ', List.concat_eq_append, MComponent.toPreSlice]
  congr 1
  · apply List.ofFn_inj.mpr
    funext i
    change (⟨t.relocatedSets 0 i.castSucc, (t.relocatedRank 0 i.castSucc).val⟩ : PreEntry Q)
      = ⟨(t.comps 0).sets i, ((t.comps 0).rank i).val⟩
    rw [StepState.relocatedSets_castSucc, StepState.relocatedRank_castSucc,
      Relocate.Scircle, single_Wi, Set.sdiff_empty]
    rfl
  · rw [List.cons.injEq]
    refine ⟨?_, rfl⟩
    change (⟨t.relocatedSets 0 (Fin.last (t.comps 0).arity),
        (t.relocatedRank 0 (Fin.last (t.comps 0).arity)).val⟩ : PreEntry Q)
      = ⟨∅, t.poolSize⟩
    rw [StepState.relocatedSets_last, StepState.relocatedRank_last, hnew]
    rfl

/-- The stepped component of the single setup is the base pipeline's `step`. -/
lemma single_mStep_comp_toPreSlice (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) :
    ((mStep nba (MacroState.single poolSize c) x).comps 0).toPreSlice
      = LeanNbadet.Determinize.step nba c x := by
  have h := MComponent.ofComponent_step_toPreSlice nba c x
    ((MacroState.single poolSize c).stepPool)
    (by
      simp only [single_stepPool]
      omega)
  simpa [MacroState.mStep, MacroState.single, MacroState.offset, MacroState.offsetNat]
    using h

/-- Ranks produced by the base `step` stay below `poolSize + arity`. -/
lemma step_ranks_lt (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ LeanNbadet.Determinize.step nba c x) :
    e.r < poolSize + c.arity := by
  rcases step_entry_shape nba c x e he with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact Nat.add_lt_add_left p.isLt poolSize
  · exact lt_of_lt_of_le (c.rank p).isLt (Nat.le_add_right poolSize c.arity)

/-- **Relocate bridge**: after `step` and `relocate` on the single setup, the
    tuple's list is the base `step` output plus one trailing empty set with
    fresh rank `poolSize + arity` (discarded by `prune`). -/
theorem single_mReloc_toPreSlice (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) :
    ((mReloc nba (MacroState.single poolSize c) x).comps 0).toPreSlice
      = LeanNbadet.Determinize.step nba c x ++ [⟨∅, poolSize + c.arity⟩] := by
  have hsplit := relocatedComp_toPreSlice_single
    (mStep nba (MacroState.single poolSize c) x) (single_Snew nba c x)
  have hstep := single_mStep_comp_toPreSlice nba c x
  rw [mReloc]
  change ((mStep nba (MacroState.single poolSize c) x).relocatedComp 0).toPreSlice
      = LeanNbadet.Determinize.step nba c x ++ [⟨∅, poolSize + c.arity⟩]
  rw [hsplit, hstep]
  congr 1
  rw [List.cons.injEq]
  refine ⟨?_, rfl⟩
  rw [show (mStep nba (MacroState.single poolSize c) x).poolSize = poolSize + c.arity
      from single_stepPool c]

/-- The single setup has exactly one tuple index. -/
lemma single_fin_eq_zero (i : Fin (ModularSetup.single (Q := Q)).m) :
    i = 0 := by
  have := i.isLt
  simpa [ModularSetup.single] using this

/-- The single setup's per-tuple prune has the base slice and green signal. -/
lemma single_pruneTuple_slice_green (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (pruneTuple nba (MacroState.single poolSize c) x dec 0).slice
        = (prune (LeanNbadet.Determinize.step nba c x)).slice ∧
    (pruneTuple nba (MacroState.single poolSize c) x dec 0).green
        = (prune (LeanNbadet.Determinize.step nba c x)).green := by
  have h := prune_snoc_empty_slice_green (LeanNbadet.Determinize.step nba c x)
    (poolSize + c.arity) (step_ranks_lt nba c x)
  unfold pruneTuple MComponent.mPrune
  rw [single_mReloc_toPreSlice]
  exact h

/-- The single setup's per-tuple prune adds only the fresh rank to `red`. -/
lemma single_pruneTuple_red (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (pruneTuple nba (MacroState.single poolSize c) x dec 0).red
        = (prune (LeanNbadet.Determinize.step nba c x)).red ∪ {poolSize + c.arity} := by
  ext y
  rw [Set.mem_union, Set.mem_singleton_iff]
  unfold pruneTuple MComponent.mPrune
  rw [single_mReloc_toPreSlice]
  exact mem_pruneR_snoc_empty (LeanNbadet.Determinize.step nba c x)
    (poolSize + c.arity) (step_ranks_lt nba c x) y

/-- The single setup's global green signal is the base green signal. -/
lemma single_mGreen (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    mGreen nba (MacroState.single poolSize c) x dec
        = (prune (LeanNbadet.Determinize.step nba c x)).green := by
  rw [mGreen]
  have h0 : (fun i : Fin (ModularSetup.single (Q := Q)).m =>
        (pruneTuple nba (MacroState.single poolSize c) x dec i).green)
      = fun _ => (prune (LeanNbadet.Determinize.step nba c x)).green := by
    funext i
    rw [single_fin_eq_zero i]
    exact (single_pruneTuple_slice_green nba c x (dec := dec)).2
  rw [h0]
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact hi
  · intro hy
    exact ⟨0, hy⟩

/-- The single setup's global red signal is the base red signal plus the fresh
    rank. -/
lemma single_mRed (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    mRed nba (MacroState.single poolSize c) x dec
        = (prune (LeanNbadet.Determinize.step nba c x)).red ∪ {poolSize + c.arity} := by
  rw [mRed]
  have h0 : (fun i : Fin (ModularSetup.single (Q := Q)).m =>
        (pruneTuple nba (MacroState.single poolSize c) x dec i).red)
      = fun _ => (prune (LeanNbadet.Determinize.step nba c x)).red ∪ {poolSize + c.arity} := by
    funext i
    rw [single_fin_eq_zero i]
    exact single_pruneTuple_red nba c x (dec := dec)
  rw [h0]
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact hi
  · intro hy
    exact ⟨0, hy⟩

/-- **The single setup's dominating rank is the base `domRank`** (when the base
    transition has a genuine event, i.e. is not in the `A = ∅` sentinel
    regime). -/
lemma single_dominantRank (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnd : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      < 2 * Fintype.card Q + 1) :
    dominantRank nba (MacroState.single poolSize c) x dec
        = (prune (LeanNbadet.Determinize.step nba c x)).domRank := by
  classical
  have hgreen := single_mGreen nba c x (dec := dec)
  have hred := single_mRed nba c x (dec := dec)
  have hbase_ne : pruneA (LeanNbadet.Determinize.step nba c x) ≠ [] := by
    intro hnil
    rw [prune_domRank', hnil] at hnd
    simp [List.minD] at hnd
  have hmem : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      ∈ mEvents nba (MacroState.single poolSize c) x dec := by
    have hA : (prune (LeanNbadet.Determinize.step nba c x)).domRank
        ∈ pruneA (LeanNbadet.Determinize.step nba c x) :=
      minD_mem_of_ne_nil (d := 2 * Fintype.card Q + 1) hbase_ne
    have hA' := (mem_pruneA (LeanNbadet.Determinize.step nba c x) _).mp hA
    rw [mEvents, hgreen, hred]
    rcases hA' with hg | hr
    · exact Or.inl hg
    · exact Or.inr (Or.inl hr)
  have hne : (mEvents nba (MacroState.single poolSize c) x dec).Nonempty :=
    ⟨_, hmem⟩
  have hbound : ∀ b ∈ mEvents nba (MacroState.single poolSize c) x dec,
      (prune (LeanNbadet.Determinize.step nba c x)).domRank ≤ b := by
    intro b hb
    rw [mEvents, hgreen, hred] at hb
    have hlt : b ∈ pruneA (LeanNbadet.Determinize.step nba c x) ∨ b = poolSize + c.arity := by
      rcases hb with hb | hb
      · exact Or.inl ((mem_pruneA _ b).mpr (Or.inl hb))
      · rcases hb with hb | hb
        · exact Or.inl ((mem_pruneA _ b).mpr (Or.inr hb))
        · exact Or.inr hb
    rcases hlt with hb' | rfl
    · exact List.minD_le_of_mem _ _ _ hb'
    · have hdom : (prune (LeanNbadet.Determinize.step nba c x)).domRank
          ≤ List.minD (2 * Fintype.card Q + 1) (pruneA (LeanNbadet.Determinize.step nba c x)) := by
        rw [prune_domRank']
      obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hbase_ne
      have hlt0 : a0 < poolSize + c.arity := by
        have hA' := (mem_pruneA (LeanNbadet.Determinize.step nba c x) a0).mp ha0
        rcases hA' with hg | hr
        · rw [prune_green, Set.mem_ofPred_eq, List.mem_filter] at hg
          exact prune_slice_ranks_lt _ _ (step_ranks_lt nba c x) a0 hg.1
        · rw [prune_red, Set.mem_ofPred_eq, List.mem_filter] at hr
          have hx2 := pruneWalk_imgAlphaHat_subset (LeanNbadet.Determinize.step nba c x)
            none [] ⟨[], [], []⟩ a0 hr.1
          rcases hx2 with hx2 | hx2
          · simp at hx2
          · obtain ⟨e', he', hxe⟩ := List.mem_map.mp hx2
            rw [← hxe]
            exact step_ranks_lt nba c x e' he'
      exact le_of_lt (lt_of_le_of_lt (List.minD_le_of_mem _ _ _ ha0) hlt0)
  rw [dominantRank]
  rw [dite_eq_left hne]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · rw [Nat.sInf_def hne, Nat.le_find_iff hne]
    intro m hm hmS
    exact absurd (hbound m hmS) (Nat.not_le_of_lt hm)

/-- Strategy specs agree when the slice, rank and green arguments agree
    (the positivity proofs are proof-irrelevant). -/
lemma choose_mergeSlice_congr (σs : MergeStrategy Q)
    {ps₁ ps₂ : PreSlice Q} {k₁ k₂ : ℕ} {g₁ g₂ : Set ℕ}
    (h : ps₁ = ps₂) (hk : k₁ = k₂) (hg : g₁ = g₂)
    (h₁ : 0 < ps₁.length) (h₂ : 0 < ps₂.length) :
    mergeSlice ps₁ (σs.choose ps₁ k₁ g₁ h₁) = mergeSlice ps₂ (σs.choose ps₂ k₂ g₂ h₂) := by
  subst h; subst hk; subst hg
  rfl

/-- **The single setup's merged slice is the base merge** (at the base's
    dominating rank and green set, hence the same strategy spec as
    `transSliceM`), provided the base transition has a genuine event. -/
theorem single_mergedSlices (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (LeanNbadet.Determinize.step nba c x)).slice.length)
    (hnd : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      < 2 * Fintype.card Q + 1) :
    mergedSlices nba (MacroState.single poolSize c) x dec σs 0
      = mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
          (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
            (prune (LeanNbadet.Determinize.step nba c x)).domRank
            (prune (LeanNbadet.Determinize.step nba c x)).green hne) := by
  have hslice := (single_pruneTuple_slice_green nba c x (dec := dec)).1
  have hgreen := single_mGreen nba c x (dec := dec)
  have hk := single_dominantRank nba c x (dec := dec) hnd
  have hm : 0 < (pruneTuple nba (MacroState.single poolSize c) x dec 0).slice.length := by
    rw [hslice]; exact hne
  rw [mergedSlices_pos nba (MacroState.single poolSize c) x dec σs 0 hm]
  exact choose_mergeSlice_congr σs hslice hk hgreen hm hne

/-- The concatenated ranks of the single setup are the tuple's rank list. -/
lemma allRanks_single (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] (σs : MergeStrategy Q) :
    allRanks nba (MacroState.single poolSize c) x dec σs
      = (mergedSlices nba (MacroState.single poolSize c) x dec σs 0).map (·.r) := by
  unfold allRanks
  change (List.ofFn fun i : Fin 1 =>
      List.map (fun x => x.r) (mergedSlices nba (MacroState.single poolSize c) x dec σs i)).flatten
    = List.map (fun x => x.r) (mergedSlices nba (MacroState.single poolSize c) x dec σs 0)
  rw [List.ofFn_succ']
  simp only [List.ofFn_zero, List.concat_eq_append, List.nil_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  congr 1

/-- **The successor component's list is the globally reranked merged slice**:
    `finalComp` is exactly `normalize` applied to the merged slice (on distinct
    ranks the order-preserving rerank `rankShift` is `normalize`'s rank). -/
theorem single_finalComp_toPreSlice (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q) :
    (finalComp nba (MacroState.single poolSize c) x dec σs 0).toPreSlice
      = normalize (mergedSlices nba (MacroState.single poolSize c) x dec σs 0) := by
  apply List.ext_getElem
  · rw [MComponent.toPreSlice_length, MacroState.finalComp, normalize_length]
  · intro n h1 h2
    have hn : n < (mergedSlices nba (MacroState.single poolSize c) x dec σs 0).length := by
      simpa [MComponent.toPreSlice_length, MacroState.finalComp] using h1
    have hnodup := mergedSlices_ranks_nodup nba (MacroState.single poolSize c) x dec σs 0
    have hrank := rankShift_map_eq_normalize
      (mergedSlices nba (MacroState.single poolSize c) x dec σs 0) hnodup n hn
    have hlhs : ((finalComp nba (MacroState.single poolSize c) x dec σs 0).toPreSlice)[n]'h1 =
        (⟨((mergedSlices nba (MacroState.single poolSize c) x dec σs 0)[n]'hn).s,
          rankShift (allRanks nba (MacroState.single poolSize c) x dec σs)
            ((mergedSlices nba (MacroState.single poolSize c) x dec σs 0)[n]'hn).r⟩ :
          PreEntry Q) := by
      rw [toPreSlice_getElem]
      rfl
    rw [hlhs, allRanks_single, hrank, ← normalize_get_s _ _ hn]

/-- **Component equality from data** (same pool): arity, pointwise set equality
    and pointwise rank-value equality determine the component. -/
lemma component_eq_of_data {poolSize : ℕ} {c₁ c₂ : Component Q poolSize}
    (har : c₁.arity = c₂.arity)
    (hsets : ∀ (j : ℕ) (h₁ : j < c₁.arity) (h₂ : j < c₂.arity),
      c₁.sets ⟨j, h₁⟩ = c₂.sets ⟨j, h₂⟩)
    (hrank : ∀ (j : ℕ) (h₁ : j < c₁.arity) (h₂ : j < c₂.arity),
      (c₁.rank ⟨j, h₁⟩ : ℕ) = (c₂.rank ⟨j, h₂⟩ : ℕ)) :
    c₁ = c₂ := by
  obtain ⟨rt₁, hp₁, ne₁⟩ := c₁
  obtain ⟨rt₂, hp₂, ne₂⟩ := c₂
  have hrt : rt₁ = rt₂ := by
    cases rt₁
    cases rt₂
    simp only at har hsets hrank
    cases har
    congr 1
    · funext j; exact hsets j.val j.isLt j.isLt
    · funext j; exact Fin.ext (hrank j.val j.isLt j.isLt)
  subst hrt
  rfl

/-- Two components with the same data have the same `step` slice. -/
lemma step_eq_of_compData {poolSize : ℕ} {c₁ c₂ : Component Q poolSize}
    (har : c₁.arity = c₂.arity)
    (hsets : ∀ (j : ℕ) (h₁ : j < c₁.arity) (h₂ : j < c₂.arity),
      c₁.sets ⟨j, h₁⟩ = c₂.sets ⟨j, h₂⟩)
    (hrank : ∀ (j : ℕ) (h₁ : j < c₁.arity) (h₂ : j < c₂.arity),
      (c₁.rank ⟨j, h₁⟩ : ℕ) = (c₂.rank ⟨j, h₂⟩ : ℕ)) (x : Symbol) :
    LeanNbadet.Determinize.step nba c₁ x = LeanNbadet.Determinize.step nba c₂ x := by
  rw [component_eq_of_data har hsets hrank]

/-- The start component of the single setup: one set `nba.start` with rank 0. -/
def startComponent (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty) : Component Q 1 where
  arity := 1
  arity_pos := Nat.one_pos
  sets := fun _ => nba.start
  rank := fun _ => 0
  rank_injective := fun i j _ => Subsingleton.elim i j
  disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
  nonempty := fun _ => hne

/-- **One-step shape: the modular single transition is again a single
    macro-state** with a `Component` built from the successor tuple. -/
lemma mTransition_single_eq_single (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q)
    (hpos : 0 < (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice.length) :
    ∃ c' : Component Q
        (mPool nba (MacroState.single poolSize c) x dec σs),
      mTransition nba (MacroState.single poolSize c) x dec σs
          = MacroState.single
              (mPool nba (MacroState.single poolSize c) x dec σs) c'
        ∧ MComponent.ofComponent c'
          = finalComp nba (MacroState.single poolSize c) x dec σs 0 := by
  have hslice : (pruneTuple nba (MacroState.single poolSize c) x dec 0).slice
      = (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice :=
    (single_pruneTuple_slice_green nba c x (dec := dec)).1
  have har : 0 < (finalComp nba (MacroState.single poolSize c) x dec
      σs 0).arity := by
    change 0 < (mergedSlices nba (MacroState.single poolSize c) x dec
      σs 0).length
    by_cases hm : 0 < (pruneTuple nba (MacroState.single poolSize c) x dec 0).slice.length
    · rw [mergedSlices_pos nba (MacroState.single poolSize c) x dec
          σs 0 hm, mergeSlice_length]
      omega
    · have hzero : (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice.length = 0 := by
        rw [← hslice]
        exact Nat.eq_zero_of_not_pos hm
      exact absurd hpos (by rw [hzero]; exact Nat.not_lt_zero 0)
  let c' : Component Q (mPool nba (MacroState.single poolSize c) x dec
      σs) :=
    { arity := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).arity
      arity_pos := har
      sets := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).sets
      rank := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).rank
      rank_injective := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).rank_injective
      disjoint := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).disjoint
      nonempty := fun j => finalComp_sets_nonempty nba (MacroState.single poolSize c) x dec
        σs 0 j }
  have hcomp : MComponent.ofComponent c' = finalComp nba (MacroState.single poolSize c) x dec
      σs 0 := rfl
  refine ⟨c', ?_, hcomp⟩
  have hbuf : (mStep nba (MacroState.single poolSize c) x).buffer = ∅ := by
    change nba.setImage (∅ : Set Q) x = ∅
    ext q
    simp [LTS.mem_setImage]
  have hWi : ∀ i : Fin (ModularSetup.single (Q := Q)).m,
      Relocate.Wi (ModularSetup.single (Q := Q))
        (mStep nba (MacroState.single poolSize c) x).comps i = ∅ := by
    intro i
    rw [Relocate.Wi]
    ext q
    simp [ModularSetup.single]
  have hbcirc : (mReloc nba (MacroState.single poolSize c) x).buffer = ∅ := by
    rw [MacroState.mReloc]
    change Relocate.Bcircle (ModularSetup.single (Q := Q))
      (mStep nba (MacroState.single poolSize c) x).comps
      (mStep nba (MacroState.single poolSize c) x).buffer = ∅
    rw [Relocate.Bcircle, hbuf]
    simp [hWi]
  apply MacroState.ext
  · rfl
  · exact heq_of_eq (by
      funext i
      have hi : i = 0 := by
        apply Fin.ext
        have := i.isLt
        simp [ModularSetup.single] at this ⊢
        omega
      subst hi
      exact hcomp.symm)
  · rw [show (mTransition nba (MacroState.single poolSize c) x dec
        σs).buffer
        = (mReloc nba (MacroState.single poolSize c) x).buffer from rfl, hbcirc]
    rfl

end SingleBridge

end MacroState

end LeanNbadet.Determinize
