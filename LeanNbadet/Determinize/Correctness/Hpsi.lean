/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import LeanNbadet.Determinize.Component
public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.MergeTheory
public import LeanNbadet.Determinize.Normalize
public import LeanNbadet.Determinize.PruneFacts
public import LeanNbadet.Determinize.ComponentOf
public import LeanNbadet.Determinize.Correctness.ProfileTheory
public import LeanNbadet.Determinize.Correctness.RankTree

/-!
# The ψ-translation (ANC) lemma family for `hmono` (det:1468–1496)

Standalone, explicitly-parameterized versions of the `have`-ladder that used
to live inside `hmono_step` (Soundness.lean).

**Common setup.** Fix:

* a component `c : Component Q poolSize`, a symbol `x`,
* the pipeline slices `ps = step c x`, `pr = prune ps` (we phrase hypotheses
  concretely about `(prune (step c x))` so that no `let`-unfolding is needed
  at the call sites),
* a threshold `k` with `hdom : k ≤ (prune (step c x)).domRank`,
* a "next" component `c₁ : Component Q n` (the transition's target) together
  with the two facts that tie it to the slices:
  - `hc1_rank : ∀ i : Fin c₁.arity, (c₁.rank i : ℕ) = (ns.get i).r` where
    `ns = normalize (prune (step c x)).slice`, and
  - `hc1_sets : ∀ i, c₁.sets i = (ns.get i).s`

Then every position `j` with `(c.rank j : ℕ) < k` has a surviving right-child
entry in the pruned slice; the position map `ψ j` picks the canonical slot.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ## Tree-preserving macro-state sequence (R4 foundation) -/

/-- The macro-state sequence: `c₀ = initialComponent`, `c_{i+1} = transition`.

    Thesis (det:1429–1430): "Take the run of B on w and consider its sequence
    of ranked slices s₀, s₁, … with sᵢ = (αᵢ, tᵢ)."

    The macro-state's arity changes at each step (prune may drop entries),
    so we use `∃ n, Component Q n` to package the component with its pool size. -/
structure MacroStateAt (Q : Type*) where
  /-- Size of the component's rank pool. -/
  poolSize : ℕ
  /-- The successor component. -/
  comp : Component Q poolSize

/-- Tree-preserving `macroTransition` (R4): wraps `msComponentTransition`
    (merge + normalize + preSliceToComponent), producing a `MacroStateAt`
    whose `comp.rank i = (transSliceM …).get i |>.r` (the slice's `.r` field,
    NOT `id`).  The rank tree is preserved, so `rankProfile` is a
    multi-element rank-tree path.  Parametrized by the merge strategy `σ`
    (det:1128–1133); the identity strategy recovers the Muller–Schupp
    pipeline. -/
noncomputable def macroTransition (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length) :
    MacroStateAt Q :=
  ⟨(transSliceM nba ms.comp x σ hpos).length,
   msComponentTransition nba ms.comp x σ hpos⟩

/-- **Tree-model rank (R4 core):** for `c' = macroTransition ms x hpos`,
    `(c').comp.rank i = ((normalize (prune (step ms.comp x)).slice).get i).r` —
    the rank is the slice's `.r` field (the order-respecting dense bijection),
    NOT the flat model's `rank = id`. Since the slice's ranks are distinct and
    `< ps.length`, the rank tree (`parent i = nearest j > i with rank j < rank i`)
    is non-trivial and `rankProfile` is a multi-element path. Proven by `rfl`
    (`macroTransition` via `preSliceToComponentNormalize`). -/
lemma macroTransition_rank_eq_r (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length)
    (i : Fin (macroTransition nba ms x σ hpos).comp.arity) :
    ((macroTransition nba ms x σ hpos).comp.rank i : ℕ) =
      ((transSliceM nba ms.comp x σ hpos).get
        (i : Fin (transSliceM nba ms.comp x σ hpos).length)).r := by
  rfl


/-! ## The identity-strategy bridges -/

/-- **The identity-strategy bridge:** the identity strategy's transition
    slice IS the pruned-normalized slice (`mergeSlice_identity` collapses
    the merge) — the Muller–Schupp pipeline. -/
lemma transSliceM_identity (nba : NA.Buchi Q Symbol) [Fintype Q]
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    transSliceM nba c x (identityMergeStrategy Q) hpos
      = normalize (prune (step nba c x)).slice := by
  rw [transSliceM]
  simp only [identityMergeStrategy]
  rw [mergeSlice_identity]





/-! ## The position map ψ (det:1482–1490) -/

/-! ## The σ-general position map ψσ -/

/-- The strategy's merge spec for one pipeline step (named once so the
    σ-general ψ-statements stay short; defeq to the `σs.choose` application
    inside `transSliceM`/`msComponentTransition`). -/
noncomputable def stepMergeSpec {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length) :
    MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank :=
  σs.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
    (prune (step nba c x)).green hne

/-- **The generic position map ψ (det:1482–1490 under merge):** for a `< k`
    position `j`, ψ j is the slot-map image of the surviving pruned position of
    `rightChild c j x`, for an **arbitrary** merge spec `σ` (not just
    `stepMergeSpec … σs …`).  Codomain: the merged-normalized slice's index
    space.  This is the `MergeSpec`-generic form of `hpsiσ`, so the same
    rank-profile argument applies to any merge (in particular the modular
    global-signal merge). -/
noncomputable def hpsi {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) :
    Fin c.arity → Fin (normalize (mergeSlice (prune (step nba c x)).slice σ)).length :=
  fun j =>
    if hjk : (c.rank j : ℕ) < k then
      have h_surv := rc_survives_position nba c x k j hdom hjk
      have hb : (σ.grp ⟨h_surv.choose, h_surv.choose_spec.choose⟩ : ℕ)
          < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
        rw [normalize_length, mergeSlice_length]
        exact Nat.lt_succ_of_le
          (σ.grp_le_grpMax ⟨h_surv.choose, h_surv.choose_spec.choose⟩)
      ⟨σ.grp ⟨h_surv.choose, h_surv.choose_spec.choose⟩, hb⟩
    else
      have hb : (0 : ℕ) < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
        rw [normalize_length, mergeSlice_length]; omega
      ⟨0, hb⟩

/-- ψ j at a `< k` position is the slot-map image of the `rc_survives_position`
    witness (generic form). -/
lemma hpsi_val {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    (hpsi nba c x σ k hdom j).val =
      σ.grp ⟨(rc_survives_position nba c x k j hdom hjk).choose,
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩ := by
  unfold hpsi
  rw [dite_eq_left hjk]

/-- **The σ-general position map ψσ (det:1482–1490 under merge):** for a
    `< k` position `j`, ψσ j is the slot-map image of the surviving pruned
    position of `rightChild c j x` — the σ-component's index of the same
    state-set (the `< k` groups are C1 singletons, so the slot map is exact
    there).  Codomain: the merged-normalized slice's index space, the same
    space as `msComponentTransition`'s pool size. -/
noncomputable def hpsiσ {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) :
    Fin c.arity → Fin (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).length :=
  fun j =>
    if hjk : (c.rank j : ℕ) < k then
      have h_surv := rc_survives_position nba c x k j hdom hjk
      have hne : 0 < (prune (step nba c x)).slice.length := by
        have hlen := normalize_length (prune (step nba c x)).slice; omega
      have hb : ((stepMergeSpec nba c x σs hne).grp
          ⟨h_surv.choose, h_surv.choose_spec.choose⟩ : ℕ)
          < (normalize (mergeSlice (prune (step nba c x)).slice
              (stepMergeSpec nba c x σs hne))).length := by
        rw [normalize_length, mergeSlice_length]
        exact Nat.lt_succ_of_le
          ((stepMergeSpec nba c x σs hne).grp_le_grpMax
            ⟨h_surv.choose, h_surv.choose_spec.choose⟩)
      ⟨(stepMergeSpec nba c x σs hne).grp ⟨h_surv.choose, h_surv.choose_spec.choose⟩, hb⟩
    else
      have hne : 0 < (prune (step nba c x)).slice.length := by
        have hlen := normalize_length (prune (step nba c x)).slice; omega
      have hb : (0 : ℕ) < (normalize (mergeSlice (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne))).length := by
        rw [normalize_length, mergeSlice_length]; omega
      ⟨0, hb⟩

/-- ψσ j at a `< k` position is the slot-map image of the
    `rc_survives_position` witness (the definitional core of the σ-family). -/
lemma hpsiσ_val {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    (hpsiσ nba c x σs hpos k hdom j).val =
      (stepMergeSpec nba c x σs
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)).grp
        ⟨(rc_survives_position nba c x k j hdom hjk).choose,
          (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩ := by
  unfold hpsiσ
  rw [dite_eq_left hjk]

/-- Every value `v < k` occurs as a pruned rank: `v` is an old rank (density)
    whose right child survives (`k ≤ domRank`). -/
lemma pruned_ranks_dense_of_lt_k {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (hk_arity : k ≤ c.arity)
    (hsurj : ∀ v : ℕ, v < c.arity → ∃ j : Fin c.arity, (c.rank j : ℕ) = v) :
    ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r) := by
  intro v hv
  have hv' : v < c.arity := by omega
  obtain ⟨j, hj⟩ := hsurj v hv'
  have hjk : (c.rank j : ℕ) < k := by rw [hj]; omega
  obtain ⟨idx, hidx, _, hidx_r⟩ := rc_survives_position_exact nba c x k j hdom hjk
  exact List.mem_map.mpr ⟨(prune (step nba c x)).slice.get ⟨idx, hidx⟩,
    List.get_mem _ ⟨idx, hidx⟩, hidx_r.trans hj⟩

/-- The pruned rank at the `rc_survives_position` witness is the old rank
    (the witness and the `rc_survives_position_exact` index are the same
    position, by set-injectivity). -/
lemma rc_survivor_rank {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j hdom hjk).choose,
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r
      = (c.rank j : ℕ) := by
  obtain ⟨idx, hidx, hidx_s, hidx_r⟩ := rc_survives_position_exact nba c x k j hdom hjk
  have hinj := prune_slice_set_injective (step nba c x)
    (step_pairwise_disjoint nba c x)
  have hsurv_s : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j hdom hjk).choose,
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).s
      = rightChild nba c j x :=
    (rc_survives_position nba c x k j hdom hjk).choose_spec.choose_spec.1
  have hsurv_eq : (rc_survives_position nba c x k j hdom hjk).choose = idx :=
    hinj _ idx _ hidx (hsurv_s.trans hidx_s.symm)
  have hfe : (⟨(rc_survives_position nba c x k j hdom hjk).choose,
      (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩ :
      Fin (prune (step nba c x)).slice.length) = ⟨idx, hidx⟩ := Fin.ext hsurv_eq
  rw [hfe]; exact hidx_r

/-- The generic merged-then-normalized slice `normalize ∘ merge ∘ prune ∘ step`
    for an arbitrary merge spec `σ` (the `MergeSpec`-generic `transSliceM`). -/
noncomputable def mergeNormSlice {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t) :
    PreSlice Q :=
  normalize (mergeSlice (prune (step nba c x)).slice σ)

/-- **Generic σ-transition keeps `< k` sets and ranks:** at the slot-map image
    `ψ j` of a `< k` position, the merged-normalized slice carries the right
    child's set exactly and the same dense rank as the identity pipeline
    (`MergeSpec`-generic form of `hpsiσ_trans_lt_k`). -/
lemma hpsi_trans_lt_k {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (hkt : k ≤ t)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (c.rank j : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r)) :
    ((mergeNormSlice nba c x σ)[(hpsi nba c x σ k hdom j : ℕ)]'
      (hpsi nba c x σ k hdom j).isLt).s = rightChild nba c j x
    ∧ ((mergeNormSlice nba c x σ)[(hpsi nba c x σ k hdom j : ℕ)]'
      (hpsi nba c x σ k hdom j).isLt).r
      = ((normalize (prune (step nba c x)).slice).get
        ⟨(rc_survives_position nba c x k j hdom hjk).choose, by
          rw [normalize_length]
          exact (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r := by
  obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
    rc_survives_position_exact nba c x k j hdom hjk
  have hinj := prune_slice_set_injective (step nba c x)
    (step_pairwise_disjoint nba c x)
  have hsurv_s : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j hdom hjk).choose,
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).s
      = rightChild nba c j x :=
    (rc_survives_position nba c x k j hdom hjk).choose_spec.choose_spec.1
  have hsurv_eq : (rc_survives_position nba c x k j hdom hjk).choose = idx :=
    hinj _ idx _ hidx (hsurv_s.trans hidx_s.symm)
  have hpk : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j hdom hjk).choose,
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r < k := by
    rw [rc_survivor_rank nba c x k hdom hjk]; exact hjk
  have hps_nodup : ((step nba c x).map (·.r)).Nodup := step_ranks_nodup_gen nba c x
  have hpr_nodup : (((prune (step nba c x)).slice).map (·.r)).Nodup :=
    prune_ranks_nodup _ hps_nodup
  have h_inj := ranks_injective_of_map_nodup hpr_nodup
  have hpk_dr : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j hdom hjk).choose,
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r
      < t := by
    have h1 := hpk; have h2 := hkt; omega
  have hkey := mergeSlice_trans_lt_k_get σ h_inj
    (rc_survives_position nba c x k j hdom hjk).choose
    (rc_survives_position nba c x k j hdom hjk).choose_spec.choose hpk_dr
    (by
      intro v hv
      have h1 : (((prune (step nba c x)).slice).get
          ⟨(rc_survives_position nba c x k j hdom hjk).choose,
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r
          = (c.rank j : ℕ) := rc_survivor_rank nba c x k hdom hjk
      have h2 : (((prune (step nba c x)).slice).get
          ⟨(rc_survives_position nba c x k j hdom hjk).choose,
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r
          = ((prune (step nba c x)).slice[
            (rc_survives_position nba c x k j hdom hjk).choose]'
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose).r := rfl
      exact h_val v (by omega))
  have hj := hpsi_val nba c x σ k hdom hjk
  have hdefeq : ((mergeNormSlice nba c x σ)[(hpsi nba c x σ k hdom j : ℕ)]'
      (hpsi nba c x σ k hdom j).isLt)
      = (mergeNormSlice nba c x σ).get (hpsi nba c x σ k hdom j) := rfl
  have hts_get : (mergeNormSlice nba c x σ).get (hpsi nba c x σ k hdom j)
      = (normalize (mergeSlice (prune (step nba c x)).slice σ)).get
        ⟨(σ.grp ⟨(rc_survives_position nba c x k j hdom hjk).choose,
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩ : ℕ),
          (by
            rw [normalize_length, mergeSlice_length]
            exact Nat.lt_succ_of_le (σ.grp_le_grpMax
              ⟨(rc_survives_position nba c x k j hdom hjk).choose,
                (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩))⟩ := by
    refine congrArg (mergeNormSlice nba c x σ).get ?_
    exact Fin.ext hj
  refine ⟨?_, ?_⟩
  · rw [hdefeq, hts_get]
    exact hkey.1.trans hsurv_s
  · rw [hdefeq, hts_get]
    exact hkey.2

/-- The generic merged component `preSliceToComponentNormalize (mergeSlice (prune
    (step c x)).slice σ)` — the `MergeSpec`-generic `msComponentTransition`. -/
noncomputable def hcomp {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t) :
    Component Q (mergeNormSlice nba c x σ).length := by
  have h_prune : ∀ e ∈ (prune (step nba c x)).slice, e.s.Nonempty :=
    prune_keeps_nonempty (step nba c x)
  have h_mg_ne : ∀ e ∈ mergeSlice (prune (step nba c x)).slice σ, e.s.Nonempty :=
    mergeSlice_keeps_nonempty _ h_prune
  have h_norm : ∀ e ∈ normalize (mergeSlice (prune (step nba c x)).slice σ), e.s.Nonempty :=
    normalize_keeps_nonempty _ h_mg_ne
  have hne' : ∀ i : Fin (normalize (mergeSlice (prune (step nba c x)).slice σ)).length,
      ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get i).s.Nonempty :=
    fun i => h_norm _ (List.get_mem _ i)
  have hdj : ∀ i j : Fin (normalize (mergeSlice (prune (step nba c x)).slice σ)).length,
      i ≠ j →
      Disjoint ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get i).s
        ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get j).s := by
    intro i j hij
    have hps_pair := step_pairwise_disjoint nba c x
    have hpr_pair := prune_slice_pairwise_disjoint (step nba c x) hps_pair
    have hmg_pair : (mergeSlice (prune (step nba c x)).slice σ).Pairwise
        (fun e₁ e₂ => Disjoint e₁.s e₂.s) := mergeSlice_pairwise_disjoint _ hpr_pair
    have hns_pair : (normalize (mergeSlice (prune (step nba c x)).slice σ)).Pairwise
        (fun e₁ e₂ => Disjoint e₁.s e₂.s) := normalize_preserves_pairwise_s _ hmg_pair
    by_cases hlt : i < j
    · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair i j hlt
    · have this : j < i := by omega
      exact Disjoint.symm
        ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair j i this)
  have hns_pos : 0 < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
    rw [normalize_length, mergeSlice_length]; exact Nat.succ_pos _
  exact preSliceToComponentNormalize (mergeSlice (prune (step nba c x)).slice σ)
    hns_pos hne' hdj

/-- `hcomp`'s arity is `mergeNormSlice`'s length. -/
lemma hcomp_arity_eq {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t) :
    (hcomp nba c x σ).arity = (mergeNormSlice nba c x σ).length := rfl

/-- The generic merged component's rank is the merged-normalized slice's `.r`
    field (the `MergeSpec`-generic `macroTransition_rank_eq_r`). -/
lemma hcomp_rank_eq_r {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (i : Fin (hcomp nba c x σ).arity) :
    ((hcomp nba c x σ).rank i : ℕ) =
      ((mergeNormSlice nba c x σ).get i : PreEntry Q).r := rfl

/-- `hcomp`'s sets are the merged-normalized slice's sets. -/
lemma hcomp_sets_eq {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (i : Fin (hcomp nba c x σ).arity) :
    (hcomp nba c x σ).sets i = ((mergeNormSlice nba c x σ).get i).s := rfl

/-- **The generic σ-component's rank at ψ j is at most the old rank**
    (`MergeSpec`-generic `hpsiσ_rank`). -/
lemma hpsi_rank {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (hkt : k ≤ t)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (c.rank j : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r)) :
    ((hcomp nba c x σ).rank (hpsi nba c x σ k hdom j) : ℕ) ≤ (c.rank j : ℕ) := by
  have hset_part := (hpsi_trans_lt_k nba c x σ k hdom hkt hjk h_val).2
  have hrank_def : ((hcomp nba c x σ).rank (hpsi nba c x σ k hdom j) : ℕ)
      = ((mergeNormSlice nba c x σ).get (hpsi nba c x σ k hdom j)).r := rfl
  have hgetdefeq : ((mergeNormSlice nba c x σ).get (hpsi nba c x σ k hdom j))
      = ((mergeNormSlice nba c x σ)[(hpsi nba c x σ k hdom j : ℕ)]'
        (hpsi nba c x σ k hdom j).isLt) := rfl
  rw [hrank_def, hgetdefeq, hset_part]
  have h_inj := ranks_injective_of_map_nodup
    (prune_ranks_nodup _ (step_ranks_nodup_gen nba c x))
  have h_norm_le := normalize_dense_rank_le (prune (step nba c x)).slice
    (rc_survives_position nba c x k j hdom hjk).choose
    (rc_survives_position nba c x k j hdom hjk).choose_spec.choose h_inj
  exact h_norm_le.trans (by
    have hget2 : ((prune (step nba c x)).slice[
        (rc_survives_position nba c x k j hdom hjk).choose]'
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose).r
        = (((prune (step nba c x)).slice).get
          ⟨(rc_survives_position nba c x k j hdom hjk).choose,
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r := rfl
    rw [hget2, rc_survivor_rank nba c x k hdom hjk])

/-- **Strict monotonicity of ψ on `< k` positions** (`MergeSpec`-generic
    `hpsiσ_pos_lt`). -/
lemma hpsi_pos_lt {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (hkt : k ≤ t)
    (j₁ j₂ : Fin c.arity) (hj₁ : (c.rank j₁ : ℕ) < k) (hj₂ : (c.rank j₂ : ℕ) < k)
    (hjj : (j₁ : ℕ) < (j₂ : ℕ)) :
    (hpsi nba c x σ k hdom j₁ : ℕ) < (hpsi nba c x σ k hdom j₂ : ℕ) := by
  have hs₁ := rc_survives_position nba c x k j₁ hdom hj₁
  have hs₂ := rc_survives_position nba c x k j₂ hdom hj₂
  have hv₁ := hpsi_val nba c x σ k hdom hj₁
  have hv₂ := hpsi_val nba c x σ k hdom hj₂
  have hset₁ : (((prune (step nba c x)).slice).get
      ⟨hs₁.choose, hs₁.choose_spec.choose⟩).s = rightChild nba c j₁ x :=
    hs₁.choose_spec.choose_spec.1
  have hset₂ : (((prune (step nba c x)).slice).get
      ⟨hs₂.choose, hs₂.choose_spec.choose⟩).s = rightChild nba c j₂ x :=
    hs₂.choose_spec.choose_spec.1
  have hsurv_lt := rc_pos_monotone nba c x k hdom j₁ j₂ hj₁ hj₂ hjj
    hs₁.choose hs₁.choose_spec.choose hset₁
    hs₂.choose hs₂.choose_spec.choose hset₂
  have hjj' : ((⟨hs₁.choose, hs₁.choose_spec.choose⟩ :
      Fin (prune (step nba c x)).slice.length) : ℕ) ≤
      ((⟨hs₂.choose, hs₂.choose_spec.choose⟩ :
      Fin (prune (step nba c x)).slice.length) : ℕ) := Nat.le_of_lt hsurv_lt
  have hle : σ.grp ⟨hs₁.choose, hs₁.choose_spec.choose⟩
      ≤ σ.grp ⟨hs₂.choose, hs₂.choose_spec.choose⟩ :=
    mergeSlotOf_le σ ⟨hs₁.choose, hs₁.choose_spec.choose⟩
      ⟨hs₂.choose, hs₂.choose_spec.choose⟩ hjj'
  have hpw : ((prune (step nba c x)).slice).Pairwise
      (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
    prune_slice_pairwise_disjoint (step nba c x) (step_pairwise_disjoint nba c x)
  have hne_all : ∀ e ∈ (prune (step nba c x)).slice, e.s.Nonempty :=
    prune_keeps_nonempty (step nba c x)
  have hr₁ : (((prune (step nba c x)).slice).get
      ⟨hs₁.choose, hs₁.choose_spec.choose⟩).r < k := by
    rw [rc_survivor_rank nba c x k hdom hj₁]; exact hj₁
  have hr₂ : (((prune (step nba c x)).slice).get
      ⟨hs₂.choose, hs₂.choose_spec.choose⟩).r < k := by
    rw [rc_survivor_rank nba c x k hdom hj₂]; exact hj₂
  have hr₁' : ((prune (step nba c x)).slice[
      (⟨hs₁.choose, hs₁.choose_spec.choose⟩ :
        Fin (prune (step nba c x)).slice.length)]'hs₁.choose_spec.choose).r
      < t := by
    have h1 : ((prune (step nba c x)).slice[
        (⟨hs₁.choose, hs₁.choose_spec.choose⟩ :
          Fin (prune (step nba c x)).slice.length)]'hs₁.choose_spec.choose).r < k := hr₁
    have h2 := hkt
    omega
  have hr₂' : ((prune (step nba c x)).slice[
      (⟨hs₂.choose, hs₂.choose_spec.choose⟩ :
        Fin (prune (step nba c x)).slice.length)]'hs₂.choose_spec.choose).r
      < t := by
    have h1 : ((prune (step nba c x)).slice[
        (⟨hs₂.choose, hs₂.choose_spec.choose⟩ :
          Fin (prune (step nba c x)).slice.length)]'hs₂.choose_spec.choose).r < k := hr₂
    have h2 := hkt
    omega
  have hne_slots : σ.grp ⟨hs₁.choose, hs₁.choose_spec.choose⟩
      ≠ σ.grp ⟨hs₂.choose, hs₂.choose_spec.choose⟩ := by
    intro heq
    have heq' : (mergeSlotOf σ
        ⟨hs₁.choose, hs₁.choose_spec.choose⟩ : ℕ)
        = (mergeSlotOf σ ⟨hs₂.choose, hs₂.choose_spec.choose⟩ : ℕ) := heq
    have hslots := mergeSlotOf_inj_of_lt_k σ hpw hne_all
      ⟨hs₁.choose, hs₁.choose_spec.choose⟩ ⟨hs₂.choose, hs₂.choose_spec.choose⟩
      hr₁' hr₂' heq'
    have hs₁eq : hs₁.choose = hs₂.choose := hslots
    omega
  rw [hv₁, hv₂]
  omega

/-- **Order reflection for ψ:** on `< k` positions, `ψ j < ψ m` implies `j < m`
    (`MergeSpec`-generic `lt_of_hpsiσ_lt`). -/
lemma lt_of_hpsi_lt {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (hkt : k ≤ t)
    {j m : Fin c.arity} (hj : (c.rank j : ℕ) < k) (hm : (c.rank m : ℕ) < k)
    (h : (hpsi nba c x σ k hdom j : ℕ) < (hpsi nba c x σ k hdom m : ℕ)) :
    (j : ℕ) < (m : ℕ) := by
  by_contra hne_jm
  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
  · have := hpsi_pos_lt nba c x σ k hdom hkt m j hm hj hmlt
    omega
  · have hmj : m = j := Fin.ext hmeq
    subst hmj
    omega


/-- **The σ-transition keeps `< k` sets and ranks (M4.4b, engine-facing):**
    at the slot-map image ψσ j of a `< k` position, the merged-normalized
    transition slice carries the right child's set exactly and the same dense
    rank as the identity pipeline — so the σ-component's `< k` region is the
    identity component's `< k` region, reindexed by the slot map. -/
lemma hpsiσ_trans_lt_k {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (c.rank j : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r)) :
    ((transSliceM nba c x σs hpos)[(hpsiσ nba c x σs hpos k hdom j : ℕ)]'
      (hpsiσ nba c x σs hpos k hdom j).isLt).s = rightChild nba c j x
    ∧ ((transSliceM nba c x σs hpos)[(hpsiσ nba c x σs hpos k hdom j : ℕ)]'
      (hpsiσ nba c x σs hpos k hdom j).isLt).r
      = ((normalize (prune (step nba c x)).slice).get
        ⟨(rc_survives_position nba c x k j hdom hjk).choose, by
          rw [normalize_length]
          exact (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice; omega
  obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
    rc_survives_position_exact nba c x k j hdom hjk
  have hinj := prune_slice_set_injective (step nba c x)
    (step_pairwise_disjoint nba c x)
  have hsurv_s : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j hdom hjk).choose,
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).s
      = rightChild nba c j x :=
    (rc_survives_position nba c x k j hdom hjk).choose_spec.choose_spec.1
  have hsurv_eq : (rc_survives_position nba c x k j hdom hjk).choose = idx :=
    hinj _ idx _ hidx (hsurv_s.trans hidx_s.symm)
  -- the pruned rank at the survivor is the old rank < k
  have hpk : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j hdom hjk).choose,
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r < k := by
    rw [rc_survivor_rank nba c x k hdom hjk]; exact hjk
  -- the transport lemma applied at the survivor position (its k is the
  -- merge spec's domRank; the survivor's rank < k ≤ domRank)
  have hps_nodup : ((step nba c x).map (·.r)).Nodup := step_ranks_nodup_gen nba c x
  have hpr_nodup : (((prune (step nba c x)).slice).map (·.r)).Nodup :=
    prune_ranks_nodup _ hps_nodup
  have h_inj := ranks_injective_of_map_nodup hpr_nodup
  have hpk_dr : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j hdom hjk).choose,
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r
      < (prune (step nba c x)).domRank := by
    have h1 := hpk
    have h2 := hdom
    omega
  -- the survivor's pruned value is the old rank < k (rc_survivor_rank), so
  -- the below-value quiet fact follows from the below-k quiet fact
  have hkey := mergeSlice_trans_lt_k_get (stepMergeSpec nba c x σs hne) h_inj
    (rc_survives_position nba c x k j hdom hjk).choose
    (rc_survives_position nba c x k j hdom hjk).choose_spec.choose hpk_dr
    (by
      intro v hv
      have h1 : (((prune (step nba c x)).slice).get
          ⟨(rc_survives_position nba c x k j hdom hjk).choose,
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r
          = (c.rank j : ℕ) := rc_survivor_rank nba c x k hdom hjk
      have h2 : (((prune (step nba c x)).slice).get
          ⟨(rc_survives_position nba c x k j hdom hjk).choose,
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r
          = ((prune (step nba c x)).slice[
            (rc_survives_position nba c x k j hdom hjk).choose]'
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose).r := rfl
      exact h_val v (by omega))
  -- term-level bridges (no motive issues): the goal's getElem IS the plain
  -- List.get (rfl), and the ψσ index IS the slot-map image (Fin.ext), so the
  -- whole getElem value transports by congrArg on the PreEntry
  have hj := hpsiσ_val nba c x σs hpos k hdom hjk
  have hdefeq : ((transSliceM nba c x σs hpos)[(hpsiσ nba c x σs hpos k hdom j : ℕ)]'
      (hpsiσ nba c x σs hpos k hdom j).isLt)
      = (transSliceM nba c x σs hpos).get (hpsiσ nba c x σs hpos k hdom j) := rfl
  have hts_get : (transSliceM nba c x σs hpos).get (hpsiσ nba c x σs hpos k hdom j)
      = (normalize (mergeSlice (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne))).get
        ⟨((stepMergeSpec nba c x σs hne).grp
          ⟨(rc_survives_position nba c x k j hdom hjk).choose,
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩ : ℕ),
          (by
            rw [normalize_length, mergeSlice_length]
            exact Nat.lt_succ_of_le ((stepMergeSpec nba c x σs hne).grp_le_grpMax
              ⟨(rc_survives_position nba c x k j hdom hjk).choose,
                (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩))⟩ := by
    refine congrArg (transSliceM nba c x σs hpos).get ?_
    exact Fin.ext hj
  refine ⟨?_, ?_⟩
  · rw [hdefeq, hts_get]
    exact hkey.1.trans hsurv_s
  · rw [hdefeq, hts_get]
    exact hkey.2

/-- **Strict monotonicity of ψσ on `< k` positions (det:1482–1490 under
    merge):** for `< k` positions `j₁ < j₂`, the slot-map images satisfy
    `ψσ j₁ < ψσ j₂` — the survivors are ordered (`rc_pos_monotone`), the slot
    map is monotone, and `< k` positions sit in singleton groups so distinct
    survivors land in distinct slots (`mergeSlotOf_inj_of_lt_k`). -/
lemma hpsiσ_pos_lt {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (j₁ j₂ : Fin c.arity) (hj₁ : (c.rank j₁ : ℕ) < k) (hj₂ : (c.rank j₂ : ℕ) < k)
    (hjj : (j₁ : ℕ) < (j₂ : ℕ)) :
    (hpsiσ nba c x σs hpos k hdom j₁ : ℕ) < (hpsiσ nba c x σs hpos k hdom j₂ : ℕ) := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice; omega
  have hs₁ := rc_survives_position nba c x k j₁ hdom hj₁
  have hs₂ := rc_survives_position nba c x k j₂ hdom hj₂
  -- the slot values of ψσ (hpsiσ_val), in the explicit stepMergeSpec form
  have hv₁ := hpsiσ_val nba c x σs hpos k hdom hj₁
  have hv₂ := hpsiσ_val nba c x σs hpos k hdom hj₂
  -- the survivors are ordered (the identity-pipeline fact)
  have hset₁ : (((prune (step nba c x)).slice).get
      ⟨hs₁.choose, hs₁.choose_spec.choose⟩).s = rightChild nba c j₁ x :=
    hs₁.choose_spec.choose_spec.1
  have hset₂ : (((prune (step nba c x)).slice).get
      ⟨hs₂.choose, hs₂.choose_spec.choose⟩).s = rightChild nba c j₂ x :=
    hs₂.choose_spec.choose_spec.1
  have hsurv_lt := rc_pos_monotone nba c x k hdom j₁ j₂ hj₁ hj₂ hjj
    hs₁.choose hs₁.choose_spec.choose hset₁
    hs₂.choose hs₂.choose_spec.choose hset₂
  -- the slot map is monotone, and < k positions sit in singleton groups so
  -- distinct survivors land in distinct slots
  have hjj' : ((⟨hs₁.choose, hs₁.choose_spec.choose⟩ :
      Fin (prune (step nba c x)).slice.length) : ℕ) ≤
      ((⟨hs₂.choose, hs₂.choose_spec.choose⟩ :
      Fin (prune (step nba c x)).slice.length) : ℕ) := Nat.le_of_lt hsurv_lt
  have hle : (stepMergeSpec nba c x σs hne).grp
      ⟨hs₁.choose, hs₁.choose_spec.choose⟩
      ≤ (stepMergeSpec nba c x σs hne).grp
      ⟨hs₂.choose, hs₂.choose_spec.choose⟩ :=
    mergeSlotOf_le (stepMergeSpec nba c x σs hne) ⟨hs₁.choose, hs₁.choose_spec.choose⟩
      ⟨hs₂.choose, hs₂.choose_spec.choose⟩ hjj'
  have hpw : ((prune (step nba c x)).slice).Pairwise
      (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
    prune_slice_pairwise_disjoint (step nba c x) (step_pairwise_disjoint nba c x)
  have hne_all : ∀ e ∈ (prune (step nba c x)).slice, e.s.Nonempty :=
    prune_keeps_nonempty (step nba c x)
  have hr₁ : (((prune (step nba c x)).slice).get
      ⟨hs₁.choose, hs₁.choose_spec.choose⟩).r < k := by
    rw [rc_survivor_rank nba c x k hdom hj₁]; exact hj₁
  have hr₂ : (((prune (step nba c x)).slice).get
      ⟨hs₂.choose, hs₂.choose_spec.choose⟩).r < k := by
    rw [rc_survivor_rank nba c x k hdom hj₂]; exact hj₂
  have hr₁' : ((prune (step nba c x)).slice[
      (⟨hs₁.choose, hs₁.choose_spec.choose⟩ :
        Fin (prune (step nba c x)).slice.length)]'hs₁.choose_spec.choose).r
      < (prune (step nba c x)).domRank := by
    have h1 : ((prune (step nba c x)).slice[
        (⟨hs₁.choose, hs₁.choose_spec.choose⟩ :
          Fin (prune (step nba c x)).slice.length)]'hs₁.choose_spec.choose).r < k := hr₁
    have h2 := hdom
    omega
  have hr₂' : ((prune (step nba c x)).slice[
      (⟨hs₂.choose, hs₂.choose_spec.choose⟩ :
        Fin (prune (step nba c x)).slice.length)]'hs₂.choose_spec.choose).r
      < (prune (step nba c x)).domRank := by
    have h1 : ((prune (step nba c x)).slice[
        (⟨hs₂.choose, hs₂.choose_spec.choose⟩ :
          Fin (prune (step nba c x)).slice.length)]'hs₂.choose_spec.choose).r < k := hr₂
    have h2 := hdom
    omega
  have hne_slots : (stepMergeSpec nba c x σs hne).grp
      ⟨hs₁.choose, hs₁.choose_spec.choose⟩
      ≠ (stepMergeSpec nba c x σs hne).grp
      ⟨hs₂.choose, hs₂.choose_spec.choose⟩ := by
    intro heq
    have heq' : (mergeSlotOf (stepMergeSpec nba c x σs hne)
        ⟨hs₁.choose, hs₁.choose_spec.choose⟩ : ℕ)
        = (mergeSlotOf (stepMergeSpec nba c x σs hne)
        ⟨hs₂.choose, hs₂.choose_spec.choose⟩ : ℕ) := heq
    have hslots := mergeSlotOf_inj_of_lt_k (stepMergeSpec nba c x σs hne) hpw hne_all
      ⟨hs₁.choose, hs₁.choose_spec.choose⟩ ⟨hs₂.choose, hs₂.choose_spec.choose⟩
      hr₁' hr₂' heq'
    have hs₁eq : hs₁.choose = hs₂.choose := hslots
    omega
  rw [hv₁, hv₂]
  omega

/-- **Order reflection for ψσ:** on `< k` positions, `ψσ j < ψσ m` implies
    `j < m` (strict monotonicity `hpsiσ_pos_lt` plus trichotomy). -/
lemma lt_of_hpsiσ_lt {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j m : Fin c.arity} (hj : (c.rank j : ℕ) < k) (hm : (c.rank m : ℕ) < k)
    (h : (hpsiσ nba c x σs hpos k hdom j : ℕ)
      < (hpsiσ nba c x σs hpos k hdom m : ℕ)) :
    (j : ℕ) < (m : ℕ) := by
  by_contra hne_jm
  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
  · have := hpsiσ_pos_lt nba c x σs hpos k hdom m j hm hj hmlt
    omega
  · have hmj : m = j := Fin.ext hmeq
    subst hmj
    omega

/-- **The σ-component's rank at ψσ j is at most the old rank (the σ-family's
    rank bound, mirroring `hpsi_rank`):** the σ-rank equals the identity
    pipeline's dense rank at the survivor (`hpsiσ_trans_lt_k`), which is at
    most the survivor's pruned rank (`normalize_dense_rank_le`), which is the
    old rank (`rc_survivor_rank`). -/
lemma hpsiσ_rank {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (c.rank j : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r)) :
    ((msComponentTransition nba c x σs hpos).rank
      (hpsiσ nba c x σs hpos k hdom j) : ℕ) ≤ (c.rank j : ℕ) := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice; omega
  -- the σ-rank equals the identity pipeline's dense rank at the survivor
  have hset_part := (hpsiσ_trans_lt_k nba c x σs hpos k hdom hjk h_val).2
  have hrank_def : ((msComponentTransition nba c x σs hpos).rank
      (hpsiσ nba c x σs hpos k hdom j) : ℕ)
      = ((transSliceM nba c x σs hpos).get (hpsiσ nba c x σs hpos k hdom j)).r :=
    macroTransition_rank_eq_r nba ⟨poolSize, c⟩ x σs hpos _
  have hgetdefeq : ((transSliceM nba c x σs hpos).get
      (hpsiσ nba c x σs hpos k hdom j))
      = ((transSliceM nba c x σs hpos)[(hpsiσ nba c x σs hpos k hdom j : ℕ)]'
        (hpsiσ nba c x σs hpos k hdom j).isLt) := rfl
  rw [hrank_def, hgetdefeq, hset_part]
  -- the identity's dense rank at the survivor ≤ the survivor's pruned rank
  have h_inj := ranks_injective_of_map_nodup
    (prune_ranks_nodup _ (step_ranks_nodup_gen nba c x))
  have h_norm_le := normalize_dense_rank_le (prune (step nba c x)).slice
    (rc_survives_position nba c x k j hdom hjk).choose
    (rc_survives_position nba c x k j hdom hjk).choose_spec.choose h_inj
  exact h_norm_le.trans (by
    have hget2 : ((prune (step nba c x)).slice[
        (rc_survives_position nba c x k j hdom hjk).choose]'
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose).r
        = (((prune (step nba c x)).slice).get
          ⟨(rc_survives_position nba c x k j hdom hjk).choose,
            (rc_survives_position nba c x k j hdom hjk).choose_spec.choose⟩).r := rfl
    rw [hget2, rc_survivor_rank nba c x k hdom hjk])


/-- **The ψσ count-identity (the slot-map image of the position-count):**
    the σ-slot of a `< k` position is the slot-map image of the canonical
    survivor index `#(nonempty in ps.take (2j + 1))` — the composition of
    `hpsiσ_val` with `prune_slice_slot_eq_filter_count`.  This is the
    σ-version of the engine's `hψ_sigma` count machinery, feeding the
    `hcount_mono` position-count arguments. -/
lemma hpsiσ_val_count {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (hm : (((step nba c x).take (2 * (j : ℕ) + 1)).filter
      (·.s.Nonempty)).length < (prune (step nba c x)).slice.length) :
    (hpsiσ nba c x σs hpos k hdom j).val =
      (stepMergeSpec nba c x σs
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)).grp
        ⟨(((step nba c x).take (2 * (j : ℕ) + 1)).filter (·.s.Nonempty)).length, hm⟩ := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice; omega
  have hj := hpsiσ_val nba c x σs hpos k hdom hjk
  have hsurv := rc_survives_position nba c x k j hdom hjk
  obtain ⟨h2j1, hstep_rc⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_rightChild nba c x j)
  have hstep_get : (step nba c x)[2 * (j : ℕ) + 1]'h2j1
      = ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ := hstep_rc
  have hsurv_count := prune_slice_slot_eq_filter_count (step nba c x)
    (step_pairwise_disjoint nba c x)
    (2 * (j : ℕ) + 1) h2j1
    (by
      rw [hstep_get]
      refine nonempty_of_rank_lt_domRank (step nba c x)
        ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ ?_ ?_
      · exact rightChild_rank_is_original nba c j x
      · exact hjk.trans_le hdom)
    hsurv.choose hsurv.choose_spec.choose
    (by rw [hstep_get]; exact (hsurv.choose_spec.choose_spec.1).trans (by simp))
  -- the ψσ value is the slot-map image of the survivor (hpsiσ_val); the
  -- survivor is the count; transport through the plain grp function by
  -- Fin.ext (no motives)
  rw [hj]
  refine congrArg (fun f => (stepMergeSpec nba c x σs
    (by have hlen := normalize_length (prune (step nba c x)).slice; omega)).grp f) ?_
  exact Fin.ext hsurv_count

lemma hpsi_val_count {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (hm : (((step nba c x).take (2 * (j : ℕ) + 1)).filter
      (·.s.Nonempty)).length < (prune (step nba c x)).slice.length) :
    (hpsi nba c x σ k hdom j).val =
      σ.grp ⟨(((step nba c x).take (2 * (j : ℕ) + 1)).filter (·.s.Nonempty)).length, hm⟩ := by
  have hj := hpsi_val nba c x σ k hdom hjk
  have hsurv := rc_survives_position nba c x k j hdom hjk
  obtain ⟨h2j1, hstep_rc⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_rightChild nba c x j)
  have hstep_get : (step nba c x)[2 * (j : ℕ) + 1]'h2j1
      = ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ := hstep_rc
  have hsurv_count := prune_slice_slot_eq_filter_count (step nba c x)
    (step_pairwise_disjoint nba c x)
    (2 * (j : ℕ) + 1) h2j1
    (by
      rw [hstep_get]
      refine nonempty_of_rank_lt_domRank (step nba c x)
        ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ ?_ ?_
      · exact rightChild_rank_is_original nba c j x
      · exact hjk.trans_le hdom)
    hsurv.choose hsurv.choose_spec.choose
    (by rw [hstep_get]; exact (hsurv.choose_spec.choose_spec.1).trans (by simp))
  -- the ψσ value is the slot-map image of the survivor (hpsiσ_val); the
  -- survivor is the count; transport through the plain grp function by
  -- Fin.ext (no motives)
  rw [hj]
  refine congrArg (fun f => σ.grp f) ?_
  exact Fin.ext hsurv_count

/-- **The ψσ-parent correspondence (the identity proof's `h_ψ_parent`
    under merge):** the σ-parent of a ψσ-image slot is the ψσ-image of the
    old parent.  None-case: a would-be σ-parent `z'` has smaller σ-rank, hence
    (dense↔merged-value mirror) smaller merged rank than the `< k` slot of
    `j`, hence contains a `< k` member (sInf bridge), which is a C1 singleton
    whose old position `m` then contradicts `parent_none_no_smaller`.
    Some-case: `parent_eq_some` with the ψσ ordering and the rank mirrors. -/
lemma hpsiσ_parent {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (c.rank j : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r))
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r) :
    (msComponentTransition nba c x σs hpos).parent (hpsiσ nba c x σs hpos k hdom j)
      = Option.map (hpsiσ nba c x σs hpos k hdom) (c.parent j) := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice; omega
  have hlej := hpsiσ_rank nba c x σs hpos k hdom hjk h_val
  -- bound transports: the component arity IS the merged-normalized length
  -- (defeq chain), stated in both bound forms (the slot space and the list)
  have hbnd : ∀ (n : ℕ), n < (msComponentTransition nba c x σs hpos).arity →
      n < (normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne))).length := by
    intro n hn; exact hn
  have hbndg : ∀ (n : ℕ), n < (msComponentTransition nba c x σs hpos).arity →
      n < (stepMergeSpec nba c x σs hne).grpMax + 1 := by
    intro n hn
    have h := hbnd n hn
    rw [normalize_length, mergeSlice_length] at h
    exact h
  -- the C1 singleton: the merged rank at the ψσ j₀ slot is the old rank
  have hmerged_at : ∀ (j₀ : Fin c.arity) (hj₀ : (c.rank j₀ : ℕ) < k),
      (mergedEntry (prune (step nba c x)).slice (stepMergeSpec nba c x σs hne)
        ⟨(hpsiσ nba c x σs hpos k hdom j₀ : ℕ),
          hbndg _ (hpsiσ nba c x σs hpos k hdom j₀).isLt⟩).r = (c.rank j₀ : ℕ) := by
    intro j₀ hj₀
    have hsurv₀ := rc_survives_position nba c x k j₀ hdom hj₀
    have hpk₀ : (((prune (step nba c x)).slice).get
        ⟨hsurv₀.choose, hsurv₀.choose_spec.choose⟩).r
        < (prune (step nba c x)).domRank := by
      rw [rc_survivor_rank nba c x k hdom hj₀]
      exact Nat.lt_of_lt_of_le hj₀ hdom
    have hkey := mergedEntry_rank_eq_of_lt_k (stepMergeSpec nba c x σs hne)
      ⟨hsurv₀.choose, hsurv₀.choose_spec.choose⟩ hpk₀
    have hfeq : (⟨(hpsiσ nba c x σs hpos k hdom j₀ : ℕ),
        hbndg _ (hpsiσ nba c x σs hpos k hdom j₀).isLt⟩ :
        Fin ((stepMergeSpec nba c x σs hne).grpMax + 1))
        = ⟨(stepMergeSpec nba c x σs hne).grp
        ⟨hsurv₀.choose, hsurv₀.choose_spec.choose⟩,
        mergeSlotOf_lt_grpMax (stepMergeSpec nba c x σs hne)
          ⟨hsurv₀.choose, hsurv₀.choose_spec.choose⟩⟩ := by
      refine Fin.ext ?_
      exact hpsiσ_val nba c x σs hpos k hdom hj₀
    rw [hfeq]
    exact hkey.trans (rc_survivor_rank nba c x k hdom hj₀)
  -- the C1 transport: a slot's merged value is the pruned rank of any <k
  -- member of its group
  have hc1 : ∀ (g : Fin ((stepMergeSpec nba c x σs hne).grpMax + 1))
      (i : Fin (prune (step nba c x)).slice.length)
      (hi_grp : (stepMergeSpec nba c x σs hne).grp i = (g : ℕ))
      (hi_lt : ((prune (step nba c x)).slice[i]'i.isLt).r
        < (prune (step nba c x)).domRank),
      (mergedEntry (prune (step nba c x)).slice (stepMergeSpec nba c x σs hne) g).r
        = ((prune (step nba c x)).slice[i]'i.isLt).r := by
    intro g i hi_grp hi_lt
    have hkey := mergedEntry_rank_eq_of_lt_k (stepMergeSpec nba c x σs hne) i hi_lt
    have hfeq : g = ⟨(stepMergeSpec nba c x σs hne).grp i,
        mergeSlotOf_lt_grpMax (stepMergeSpec nba c x σs hne) i⟩ := by
      refine Fin.ext ?_
      exact hi_grp.symm
    rw [hfeq]
    exact hkey
  -- the slot-map image: a slot whose group has a <k member of old rank
  -- c.rank m is the ψσ-image of m (merged ranks are distinct)
  have hslot_image : ∀ (g : Fin ((stepMergeSpec nba c x σs hne).grpMax + 1))
      (m : Fin c.arity) (hm_lt_k : (c.rank m : ℕ) < k)
      (hval : (mergedEntry (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne) g).r = (c.rank m : ℕ)),
      (hpsiσ nba c x σs hpos k hdom m : ℕ) = (g : ℕ) := by
    intro g m hm_lt_k hval
    by_contra hneq
    have hne_ranks := mergedEntry_rank_ne_of_ne (stepMergeSpec nba c x σs hne) h_inj
      ⟨(hpsiσ nba c x σs hpos k hdom m : ℕ),
        hbndg _ (hpsiσ nba c x σs hpos k hdom m).isLt⟩ g hneq
    exact hne_ranks (by rw [hmerged_at m hm_lt_k]; exact hval.symm)
  by_cases hpar : c.parent j = none
  · -- None case: no smaller rank to the right of j in c
    rw [hpar, Option.map_none]
    by_contra hne_parent
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne_parent
    have hz'_eq : (msComponentTransition nba c x σs hpos).parent
        (hpsiσ nba c x σs hpos k hdom j) = some z' := hz'.symm
    have h_psi_lt_z : (hpsiσ nba c x σs hpos k hdom j : ℕ) < z'.val :=
      parent_right_of (msComponentTransition nba c x σs hpos) hz'_eq
    have h_rk_z_lt : ((msComponentTransition nba c x σs hpos).rank z' : ℕ)
        < ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom j) : ℕ) :=
      Fin.lt_def.mpr (parent_rank_lt (msComponentTransition nba c x σs hpos) hz'_eq)
    have h_rk_z_lt_k : ((msComponentTransition nba c x σs hpos).rank z' : ℕ) < k := by
      have h1 := hlej; have h2 := h_rk_z_lt; omega
    -- the σ-ranks are the dense ranks of the merged-normalized slice
    have hrank_z : ((msComponentTransition nba c x σs hpos).rank z' : ℕ)
        = ((normalize (mergeSlice (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne)))[(z'.val : ℕ)]'
        (hbnd z'.val z'.isLt)).r := rfl
    have hrank_j : ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom j) : ℕ)
        = ((normalize (mergeSlice (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne)))[(hpsiσ nba c x σs hpos k hdom j : ℕ)]'
        (hbnd _ (hpsiσ nba c x σs hpos k hdom j).isLt)).r := rfl
    -- the dense↔merged-value mirror: merged(z') < merged(slot of ψσ j)
    have hmirror := (normalize_mergeSlice_rank_lt_iff (stepMergeSpec nba c x σs hne) h_inj
      ⟨z'.val, hbndg z'.val z'.isLt⟩
      ⟨(hpsiσ nba c x σs hpos k hdom j : ℕ),
        hbndg _ (hpsiσ nba c x σs hpos k hdom j).isLt⟩).mpr
      (by rw [← hrank_z, ← hrank_j]; exact h_rk_z_lt)
    have hmerged_z_lt : (mergedEntry (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne)
        ⟨z'.val, hbndg z'.val z'.isLt⟩).r
        < (c.rank j : ℕ) := by rw [← hmerged_at j hjk]; exact hmirror
    -- the z' group contains a < k member (sInf bridge), which classifies as
    -- an old rank (fresh ranks are ≥ poolSize > c.rank j > merged(z'))
    obtain ⟨i, hi_grp, hi_lt⟩ := (mergedEntry_rank_lt_iff_exists_lt
      (stepMergeSpec nba c x σs hne)
      ⟨z'.val, hbndg z'.val z'.isLt⟩).mp
      (by have h1 := hmerged_z_lt; have h2 := hjk; have h3 := hdom; omega)
    have hz_c1 := hc1 ⟨z'.val, hbndg z'.val z'.isLt⟩ i hi_grp hi_lt
    have hi_lt_k : ((prune (step nba c x)).slice[i]'i.isLt).r < k := by
      have h1 := hmerged_z_lt; have h2 := hjk; omega
    have h_class := pruned_lt_domRank_origin nba c x k hdom
      ((prune (step nba c x)).slice[i]'i.isLt).r
      (List.mem_map.mpr ⟨(prune (step nba c x)).slice[i]'i.isLt,
        List.getElem_mem i.isLt, rfl⟩) hi_lt_k
    rcases h_class with ⟨m, hm_rk⟩ | hfresh
    · -- old case: z' is the ψσ-image of m, forcing j < m against the none-parent
      have hm_lt_k : (c.rank m : ℕ) < k := by rw [← hm_rk]; exact hi_lt_k
      have hz_is_psim : (hpsiσ nba c x σs hpos k hdom m : ℕ) = z'.val :=
        hslot_image ⟨z'.val, hbndg z'.val z'.isLt⟩ m hm_lt_k
          (by rw [hc1 ⟨z'.val, hbndg z'.val z'.isLt⟩ i hi_grp hi_lt]; exact hm_rk)
      -- ψσ j < ψσ m, hence j < m (trichotomy + strict monotonicity)
      have h_psi_j_lt_m : (hpsiσ nba c x σs hpos k hdom j : ℕ)
          < (hpsiσ nba c x σs hpos k hdom m : ℕ) := by
        rw [hz_is_psim]; exact h_psi_lt_z
      have h_j_lt_m : (j : ℕ) < m :=
        lt_of_hpsiσ_lt nba c x σs hpos k hdom hjk hm_lt_k h_psi_j_lt_m
      have hn := Fin.le_def.mp (parent_none_no_smaller c hpar h_j_lt_m)
      omega
    · -- fresh: poolSize ≤ merged(z') < c.rank j < poolSize
      have hlt_pool : (c.rank j : ℕ) < poolSize := (c.rank j).isLt
      omega
  · -- Some case: c.parent j = some q
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    have hpar_eq : c.parent j = some q := hq.symm
    rw [hpar_eq, Option.map_some]
    have hj_lt_q : (j : ℕ) < q := parent_right_of c hpar_eq
    have hq_rk_lt : c.rank q < c.rank j := parent_rank_lt c hpar_eq
    have hq_lt_k : (c.rank q : ℕ) < k := by have := hjk; omega
    have h_psi_lt : (hpsiσ nba c x σs hpos k hdom j : ℕ)
        < (hpsiσ nba c x σs hpos k hdom q : ℕ) :=
      hpsiσ_pos_lt nba c x σs hpos k hdom j q hjk hq_lt_k hj_lt_q
    have hrank_j : ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom j) : ℕ)
        = ((normalize (mergeSlice (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne)))[(hpsiσ nba c x σs hpos k hdom j : ℕ)]'
        (hbnd _ (hpsiσ nba c x σs hpos k hdom j).isLt)).r := rfl
    have hrank_q : ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom q) : ℕ)
        = ((normalize (mergeSlice (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne)))[(hpsiσ nba c x σs hpos k hdom q : ℕ)]'
        (hbnd _ (hpsiσ nba c x σs hpos k hdom q).isLt)).r := rfl
    -- the σ-rank at ψσ q is < the σ-rank at ψσ j (the merged-value mirror)
    have h_rk_q_lt_j : ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom q) : ℕ)
        < ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom j) : ℕ) := by
      have hlt := (normalize_mergeSlice_rank_lt_iff (stepMergeSpec nba c x σs hne) h_inj
        ⟨(hpsiσ nba c x σs hpos k hdom q : ℕ),
          hbndg _ (hpsiσ nba c x σs hpos k hdom q).isLt⟩
        ⟨(hpsiσ nba c x σs hpos k hdom j : ℕ),
          hbndg _ (hpsiσ nba c x σs hpos k hdom j).isLt⟩).mp
        (by rw [hmerged_at q hq_lt_k, hmerged_at j hjk]; exact Fin.lt_def.mpr hq_rk_lt)
      rw [hrank_q, hrank_j]
      exact hlt
    -- minimality: every slot strictly between has σ-rank ≥ the σ-rank at ψσ j
    have hmin : ∀ (k' : Fin ((msComponentTransition nba c x σs hpos).arity)),
        ((hpsiσ nba c x σs hpos k hdom j : Fin _) : ℕ) < (k' : ℕ) →
        (k' : ℕ) < ((hpsiσ nba c x σs hpos k hdom q : Fin _) : ℕ) →
        ((msComponentTransition nba c x σs hpos).rank
          (hpsiσ nba c x σs hpos k hdom j) : ℕ)
          ≤ ((msComponentTransition nba c x σs hpos).rank k' : ℕ) := by
      intro k' hkj' hkq'
      have hrank_k' : ((msComponentTransition nba c x σs hpos).rank k' : ℕ)
          = ((normalize (mergeSlice (prune (step nba c x)).slice
            (stepMergeSpec nba c x σs hne)))[(k' : ℕ)]'
          (hbnd k'.val k'.isLt)).r := rfl
      by_contra hcon
      have hrk' : ((msComponentTransition nba c x σs hpos).rank k' : ℕ)
          < ((msComponentTransition nba c x σs hpos).rank
          (hpsiσ nba c x σs hpos k hdom j) : ℕ) := by omega
      -- the dense mirror gives merged(k') < merged(ψσ j) = c.rank j < k
      have hlt_dense := (normalize_mergeSlice_rank_lt_iff
        (stepMergeSpec nba c x σs hne) h_inj
        ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩
        ⟨(hpsiσ nba c x σs hpos k hdom j : ℕ),
          hbndg _ (hpsiσ nba c x σs hpos k hdom j).isLt⟩).mpr
        (by rw [← hrank_k', ← hrank_j]; exact hrk')
      rw [hmerged_at j hjk] at hlt_dense
      have hmerged_k' : (mergedEntry (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne) ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩).r
          < (prune (step nba c x)).domRank := by
        have h1 := hlt_dense; have h2 := hjk; have h3 := hdom; omega
      -- the k' group contains a < k member (sInf bridge), classified
      obtain ⟨i, hi_grp, hi_lt⟩ := (mergedEntry_rank_lt_iff_exists_lt
        (stepMergeSpec nba c x σs hne) ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩).mp hmerged_k'
      have hz_c1 := hc1 ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩ i hi_grp hi_lt
      have hi_lt_k : ((prune (step nba c x)).slice[i]'i.isLt).r < k := by
        have h1 := hlt_dense; have h2 := hjk; omega
      have h_class := pruned_lt_domRank_origin nba c x k hdom
        ((prune (step nba c x)).slice[i]'i.isLt).r
        (List.mem_map.mpr ⟨(prune (step nba c x)).slice[i]'i.isLt,
          List.getElem_mem i.isLt, rfl⟩) hi_lt_k
      rcases h_class with ⟨m, hm_rk⟩ | hfresh
      · -- k' is the ψσ-image of m with j < m < q, against parent_interval
        have hm_lt_k : (c.rank m : ℕ) < k := by rw [← hm_rk]; exact hi_lt_k
        have hk'_is_psim : (hpsiσ nba c x σs hpos k hdom m : ℕ) = (k' : ℕ) :=
          hslot_image ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩ m hm_lt_k
            (by rw [hz_c1]; exact hm_rk)
        have h_j_lt_m : (j : ℕ) < m :=
          lt_of_hpsiσ_lt nba c x σs hpos k hdom hjk hm_lt_k
            (by rw [hk'_is_psim]; exact hkj')
        have h_m_lt_q : m < q :=
          lt_of_hpsiσ_lt nba c x σs hpos k hdom hm_lt_k hq_lt_k
            (by rw [hk'_is_psim]; exact hkq')
        have hn := Fin.le_def.mp (parent_interval c hpar_eq h_j_lt_m h_m_lt_q)
        omega
      · -- fresh: poolSize ≤ merged(k') < c.rank j < poolSize
        have hlt_pool : (c.rank j : ℕ) < poolSize := (c.rank j).isLt
        omega
    exact parent_eq_some (msComponentTransition nba c x σs hpos) h_psi_lt
      (Fin.lt_def.mpr h_rk_q_lt_j) hmin

/-- **The ψσ-parent correspondence (the identity proof's `h_ψ_parent`
    under merge):** the σ-parent of a ψσ-image slot is the ψσ-image of the
    old parent.  None-case: a would-be σ-parent `z'` has smaller σ-rank, hence
    (dense↔merged-value mirror) smaller merged rank than the `< k` slot of
    `j`, hence contains a `< k` member (sInf bridge), which is a C1 singleton
    whose old position `m` then contradicts `parent_none_no_smaller`.
    Some-case: `parent_eq_some` with the ψσ ordering and the rank mirrors. -/
lemma hpsi_parent {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (hkt : k ≤ t)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (c.rank j : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r))
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r) :
    (hcomp nba c x σ).parent (hpsi nba c x σ k hdom j)
      = Option.map (hpsi nba c x σ k hdom) (c.parent j) := by
  have hlej := hpsi_rank nba c x σ k hdom hkt hjk h_val
  -- bound transports: the component arity IS the merged-normalized length
  -- (defeq chain), stated in both bound forms (the slot space and the list)
  have hbnd : ∀ (n : ℕ), n < (hcomp nba c x σ).arity →
      n < (normalize (mergeSlice (prune (step nba c x)).slice
        σ)).length := by
    intro n hn; exact hn
  have hbndg : ∀ (n : ℕ), n < (hcomp nba c x σ).arity →
      n < σ.grpMax + 1 := by
    intro n hn
    have h := hbnd n hn
    rw [normalize_length, mergeSlice_length] at h
    exact h
  -- the C1 singleton: the merged rank at the ψσ j₀ slot is the old rank
  have hmerged_at : ∀ (j₀ : Fin c.arity) (hj₀ : (c.rank j₀ : ℕ) < k),
      (mergedEntry (prune (step nba c x)).slice σ
        ⟨(hpsi nba c x σ k hdom j₀ : ℕ),
          hbndg _ (hpsi nba c x σ k hdom j₀).isLt⟩).r = (c.rank j₀ : ℕ) := by
    intro j₀ hj₀
    have hsurv₀ := rc_survives_position nba c x k j₀ hdom hj₀
    have hpk₀ : (((prune (step nba c x)).slice).get
        ⟨hsurv₀.choose, hsurv₀.choose_spec.choose⟩).r
        < t := by
      rw [rc_survivor_rank nba c x k hdom hj₀]
      exact Nat.lt_of_lt_of_le hj₀ hkt
    have hkey := mergedEntry_rank_eq_of_lt_k σ
      ⟨hsurv₀.choose, hsurv₀.choose_spec.choose⟩ hpk₀
    have hfeq : (⟨(hpsi nba c x σ k hdom j₀ : ℕ),
        hbndg _ (hpsi nba c x σ k hdom j₀).isLt⟩ :
        Fin (σ.grpMax + 1))
        = ⟨σ.grp
        ⟨hsurv₀.choose, hsurv₀.choose_spec.choose⟩,
        mergeSlotOf_lt_grpMax σ
          ⟨hsurv₀.choose, hsurv₀.choose_spec.choose⟩⟩ := by
      refine Fin.ext ?_
      exact hpsi_val nba c x σ k hdom hj₀
    rw [hfeq]
    exact hkey.trans (rc_survivor_rank nba c x k hdom hj₀)
  -- the C1 transport: a slot's merged value is the pruned rank of any <k
  -- member of its group
  have hc1 : ∀ (g : Fin (σ.grpMax + 1))
      (i : Fin (prune (step nba c x)).slice.length)
      (hi_grp : σ.grp i = (g : ℕ))
      (hi_lt : ((prune (step nba c x)).slice[i]'i.isLt).r
        < t),
      (mergedEntry (prune (step nba c x)).slice σ g).r
        = ((prune (step nba c x)).slice[i]'i.isLt).r := by
    intro g i hi_grp hi_lt
    have hkey := mergedEntry_rank_eq_of_lt_k σ i hi_lt
    have hfeq : g = ⟨σ.grp i,
        mergeSlotOf_lt_grpMax σ i⟩ := by
      refine Fin.ext ?_
      exact hi_grp.symm
    rw [hfeq]
    exact hkey
  -- the slot-map image: a slot whose group has a <k member of old rank
  -- c.rank m is the ψσ-image of m (merged ranks are distinct)
  have hslot_image : ∀ (g : Fin (σ.grpMax + 1))
      (m : Fin c.arity) (hm_lt_k : (c.rank m : ℕ) < k)
      (hval : (mergedEntry (prune (step nba c x)).slice
        σ g).r = (c.rank m : ℕ)),
      (hpsi nba c x σ k hdom m : ℕ) = (g : ℕ) := by
    intro g m hm_lt_k hval
    by_contra hneq
    have hne_ranks := mergedEntry_rank_ne_of_ne σ h_inj
      ⟨(hpsi nba c x σ k hdom m : ℕ),
        hbndg _ (hpsi nba c x σ k hdom m).isLt⟩ g hneq
    exact hne_ranks (by rw [hmerged_at m hm_lt_k]; exact hval.symm)
  by_cases hpar : c.parent j = none
  · -- None case: no smaller rank to the right of j in c
    rw [hpar, Option.map_none]
    by_contra hne_parent
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne_parent
    have hz'_eq : (hcomp nba c x σ).parent
        (hpsi nba c x σ k hdom j) = some z' := hz'.symm
    have h_psi_lt_z : (hpsi nba c x σ k hdom j : ℕ) < z'.val :=
      parent_right_of (hcomp nba c x σ) hz'_eq
    have h_rk_z_lt : ((hcomp nba c x σ).rank z' : ℕ)
        < ((hcomp nba c x σ).rank
        (hpsi nba c x σ k hdom j) : ℕ) :=
      Fin.lt_def.mpr (parent_rank_lt (hcomp nba c x σ) hz'_eq)
    have h_rk_z_lt_k : ((hcomp nba c x σ).rank z' : ℕ) < k := by
      have h1 := hlej; have h2 := h_rk_z_lt; omega
    -- the σ-ranks are the dense ranks of the merged-normalized slice
    have hrank_z : ((hcomp nba c x σ).rank z' : ℕ)
        = ((normalize (mergeSlice (prune (step nba c x)).slice
          σ))[(z'.val : ℕ)]'
        (hbnd z'.val z'.isLt)).r := rfl
    have hrank_j : ((hcomp nba c x σ).rank
        (hpsi nba c x σ k hdom j) : ℕ)
        = ((normalize (mergeSlice (prune (step nba c x)).slice
          σ))[(hpsi nba c x σ k hdom j : ℕ)]'
        (hbnd _ (hpsi nba c x σ k hdom j).isLt)).r := rfl
    -- the dense↔merged-value mirror: merged(z') < merged(slot of ψσ j)
    have hmirror := (normalize_mergeSlice_rank_lt_iff σ h_inj
      ⟨z'.val, hbndg z'.val z'.isLt⟩
      ⟨(hpsi nba c x σ k hdom j : ℕ),
        hbndg _ (hpsi nba c x σ k hdom j).isLt⟩).mpr
      (by rw [← hrank_z, ← hrank_j]; exact h_rk_z_lt)
    have hmerged_z_lt : (mergedEntry (prune (step nba c x)).slice
        σ
        ⟨z'.val, hbndg z'.val z'.isLt⟩).r
        < (c.rank j : ℕ) := by rw [← hmerged_at j hjk]; exact hmirror
    -- the z' group contains a < k member (sInf bridge), which classifies as
    -- an old rank (fresh ranks are ≥ poolSize > c.rank j > merged(z'))
    obtain ⟨i, hi_grp, hi_lt⟩ := (mergedEntry_rank_lt_iff_exists_lt
      σ
      ⟨z'.val, hbndg z'.val z'.isLt⟩).mp
      (by have h1 := hmerged_z_lt; have h2 := hjk; have h3 := hdom; omega)
    have hz_c1 := hc1 ⟨z'.val, hbndg z'.val z'.isLt⟩ i hi_grp hi_lt
    have hi_lt_k : ((prune (step nba c x)).slice[i]'i.isLt).r < k := by
      have h1 := hmerged_z_lt; have h2 := hjk; omega
    have h_class := pruned_lt_domRank_origin nba c x k hdom
      ((prune (step nba c x)).slice[i]'i.isLt).r
      (List.mem_map.mpr ⟨(prune (step nba c x)).slice[i]'i.isLt,
        List.getElem_mem i.isLt, rfl⟩) hi_lt_k
    rcases h_class with ⟨m, hm_rk⟩ | hfresh
    · -- old case: z' is the ψσ-image of m, forcing j < m against the none-parent
      have hm_lt_k : (c.rank m : ℕ) < k := by rw [← hm_rk]; exact hi_lt_k
      have hz_is_psim : (hpsi nba c x σ k hdom m : ℕ) = z'.val :=
        hslot_image ⟨z'.val, hbndg z'.val z'.isLt⟩ m hm_lt_k
          (by rw [hc1 ⟨z'.val, hbndg z'.val z'.isLt⟩ i hi_grp hi_lt]; exact hm_rk)
      -- ψσ j < ψσ m, hence j < m (trichotomy + strict monotonicity)
      have h_psi_j_lt_m : (hpsi nba c x σ k hdom j : ℕ)
          < (hpsi nba c x σ k hdom m : ℕ) := by
        rw [hz_is_psim]; exact h_psi_lt_z
      have h_j_lt_m : (j : ℕ) < m :=
        lt_of_hpsi_lt nba c x σ k hdom hkt hjk hm_lt_k h_psi_j_lt_m
      have hn := Fin.le_def.mp (parent_none_no_smaller c hpar h_j_lt_m)
      omega
    · -- fresh: poolSize ≤ merged(z') < c.rank j < poolSize
      have hlt_pool : (c.rank j : ℕ) < poolSize := (c.rank j).isLt
      omega
  · -- Some case: c.parent j = some q
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    have hpar_eq : c.parent j = some q := hq.symm
    rw [hpar_eq, Option.map_some]
    have hj_lt_q : (j : ℕ) < q := parent_right_of c hpar_eq
    have hq_rk_lt : c.rank q < c.rank j := parent_rank_lt c hpar_eq
    have hq_lt_k : (c.rank q : ℕ) < k := by have := hjk; omega
    have h_psi_lt : (hpsi nba c x σ k hdom j : ℕ)
        < (hpsi nba c x σ k hdom q : ℕ) :=
      hpsi_pos_lt nba c x σ k hdom hkt j q hjk hq_lt_k hj_lt_q
    have hrank_j : ((hcomp nba c x σ).rank
        (hpsi nba c x σ k hdom j) : ℕ)
        = ((normalize (mergeSlice (prune (step nba c x)).slice
          σ))[(hpsi nba c x σ k hdom j : ℕ)]'
        (hbnd _ (hpsi nba c x σ k hdom j).isLt)).r := rfl
    have hrank_q : ((hcomp nba c x σ).rank
        (hpsi nba c x σ k hdom q) : ℕ)
        = ((normalize (mergeSlice (prune (step nba c x)).slice
          σ))[(hpsi nba c x σ k hdom q : ℕ)]'
        (hbnd _ (hpsi nba c x σ k hdom q).isLt)).r := rfl
    -- the σ-rank at ψσ q is < the σ-rank at ψσ j (the merged-value mirror)
    have h_rk_q_lt_j : ((hcomp nba c x σ).rank
        (hpsi nba c x σ k hdom q) : ℕ)
        < ((hcomp nba c x σ).rank
        (hpsi nba c x σ k hdom j) : ℕ) := by
      have hlt := (normalize_mergeSlice_rank_lt_iff σ h_inj
        ⟨(hpsi nba c x σ k hdom q : ℕ),
          hbndg _ (hpsi nba c x σ k hdom q).isLt⟩
        ⟨(hpsi nba c x σ k hdom j : ℕ),
          hbndg _ (hpsi nba c x σ k hdom j).isLt⟩).mp
        (by rw [hmerged_at q hq_lt_k, hmerged_at j hjk]; exact Fin.lt_def.mpr hq_rk_lt)
      rw [hrank_q, hrank_j]
      exact hlt
    -- minimality: every slot strictly between has σ-rank ≥ the σ-rank at ψσ j
    have hmin : ∀ (k' : Fin ((hcomp nba c x σ).arity)),
        ((hpsi nba c x σ k hdom j : Fin _) : ℕ) < (k' : ℕ) →
        (k' : ℕ) < ((hpsi nba c x σ k hdom q : Fin _) : ℕ) →
        ((hcomp nba c x σ).rank
          (hpsi nba c x σ k hdom j) : ℕ)
          ≤ ((hcomp nba c x σ).rank k' : ℕ) := by
      intro k' hkj' hkq'
      have hrank_k' : ((hcomp nba c x σ).rank k' : ℕ)
          = ((normalize (mergeSlice (prune (step nba c x)).slice
            σ))[(k' : ℕ)]'
          (hbnd k'.val k'.isLt)).r := rfl
      by_contra hcon
      have hrk' : ((hcomp nba c x σ).rank k' : ℕ)
          < ((hcomp nba c x σ).rank
          (hpsi nba c x σ k hdom j) : ℕ) := by omega
      -- the dense mirror gives merged(k') < merged(ψσ j) = c.rank j < k
      have hlt_dense := (normalize_mergeSlice_rank_lt_iff
        σ h_inj
        ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩
        ⟨(hpsi nba c x σ k hdom j : ℕ),
          hbndg _ (hpsi nba c x σ k hdom j).isLt⟩).mpr
        (by rw [← hrank_k', ← hrank_j]; exact hrk')
      rw [hmerged_at j hjk] at hlt_dense
      have hmerged_k' : (mergedEntry (prune (step nba c x)).slice
          σ ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩).r
          < t := by
        have h1 := hlt_dense; have h2 := hjk; have h3 := hkt; omega
      -- the k' group contains a < k member (sInf bridge), classified
      obtain ⟨i, hi_grp, hi_lt⟩ := (mergedEntry_rank_lt_iff_exists_lt
        σ ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩).mp hmerged_k'
      have hz_c1 := hc1 ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩ i hi_grp hi_lt
      have hi_lt_k : ((prune (step nba c x)).slice[i]'i.isLt).r < k := by
        have h1 := hlt_dense; have h2 := hjk; omega
      have h_class := pruned_lt_domRank_origin nba c x k hdom
        ((prune (step nba c x)).slice[i]'i.isLt).r
        (List.mem_map.mpr ⟨(prune (step nba c x)).slice[i]'i.isLt,
          List.getElem_mem i.isLt, rfl⟩) hi_lt_k
      rcases h_class with ⟨m, hm_rk⟩ | hfresh
      · -- k' is the ψσ-image of m with j < m < q, against parent_interval
        have hm_lt_k : (c.rank m : ℕ) < k := by rw [← hm_rk]; exact hi_lt_k
        have hk'_is_psim : (hpsi nba c x σ k hdom m : ℕ) = (k' : ℕ) :=
          hslot_image ⟨(k' : ℕ), hbndg k'.val k'.isLt⟩ m hm_lt_k
            (by rw [hz_c1]; exact hm_rk)
        have h_j_lt_m : (j : ℕ) < m :=
          lt_of_hpsi_lt nba c x σ k hdom hkt hjk hm_lt_k
            (by rw [hk'_is_psim]; exact hkj')
        have h_m_lt_q : m < q :=
          lt_of_hpsi_lt nba c x σ k hdom hkt hm_lt_k hq_lt_k
            (by rw [hk'_is_psim]; exact hkq')
        have hn := Fin.le_def.mp (parent_interval c hpar_eq h_j_lt_m h_m_lt_q)
        omega
      · -- fresh: poolSize ≤ merged(k') < c.rank j < poolSize
        have hlt_pool : (c.rank j : ℕ) < poolSize := (c.rank j).isLt
        omega
    exact parent_eq_some (hcomp nba c x σ) h_psi_lt
      (Fin.lt_def.mpr h_rk_q_lt_j) hmin

/-! ## The ≥k survivor floor -/

/-- **The parent-corridor window bound (M4.4c G1):** every step entry strictly
    between `J ≥ 2p` and the parent entry `2q+1` has rank `≥ rank p` — the
    left-child entries in the window carry fresh ranks `poolSize + · > rank p`
    and the right-child entries carry `rank(j/2)` with `p < j/2 < q`, so
    `parent_interval` applies. -/
lemma stepWindow_rank_ge {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol)
    {p q : Fin c.arity} (hpar : c.parent p = some q) (J : ℕ)
    (hJp : 2 * (p : ℕ) ≤ J) :
    ∀ (j : ℕ), J < j → j < 2 * (q : ℕ)+1 → ∀ (hj : j < (step nba c x).length),
    (c.rank p : ℕ) ≤ ((step nba c x)[j]'hj).r := by
  classical
  intro j hJj hjq hj
  have hpool_p : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
  rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
  · -- even: j = 2 * (j/2), the LC(j/2) entry, rank poolSize + j/2 > rank p
    have hj2 : j = 2 * (j / 2) := by
      have hdm := Nat.div_add_mod j 2
      rw [hmod] at hdm
      omega
    have hr_arity : j / 2 < c.arity := by
      have h1 : j / 2 ≤ (q : ℕ) := by omega
      exact Nat.lt_of_le_of_lt h1 q.isLt
    have h1 : (step nba c x)[j]? =
        some ⟨leftChild nba c (⟨j / 2, hr_arity⟩ : Fin c.arity) x,
          poolSize + j / 2⟩ := by
      conv_lhs => rw [hj2]
      exact step_getElem?_leftChild nba c x ⟨j / 2, hr_arity⟩
    obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
    have h2 : ((step nba c x)[j]'hj).r = poolSize + j / 2 := by
      have hEq : ((step nba c x)[j]'hj : PreEntry Q) =
          ((step nba c x)[j]'h' : PreEntry Q) := rfl
      rw [hEq, hget']
    rw [h2]
    omega
  · -- odd: j = 2 * (j/2) + 1, the RC(j/2) entry, rank = rank (j/2) ≥ rank p
    have hj2 : j = 2 * (j / 2) + 1 := by
      have hdm := Nat.div_add_mod j 2
      rw [hmod] at hdm
      omega
    have hr_arity : j / 2 < c.arity := by
      have h1 : j / 2 ≤ (q : ℕ) := by omega
      exact Nat.lt_of_le_of_lt h1 q.isLt
    have h1 : (step nba c x)[j]? =
        some ⟨rightChild nba c (⟨j / 2, hr_arity⟩ : Fin c.arity) x,
          (c.rank ⟨j / 2, hr_arity⟩ : ℕ)⟩ := by
      conv_lhs => rw [hj2]
      exact step_getElem?_rightChild nba c x ⟨j / 2, hr_arity⟩
    obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
    have h2 : ((step nba c x)[j]'hj).r = (c.rank ⟨j / 2, hr_arity⟩ : ℕ) := by
      have hEq : ((step nba c x)[j]'hj : PreEntry Q) =
          ((step nba c x)[j]'h' : PreEntry Q) := rfl
      rw [hEq, hget']
    rw [h2]
    by_cases hkp : j / 2 = p
    · rw [show (⟨j / 2, hr_arity⟩ : Fin c.arity) = p from Fin.ext (by omega)]
    · have hpi := parent_interval c hpar
        (k := ⟨j / 2, hr_arity⟩) (by simp only []; omega)
        (by simp only []; omega)
      simpa using hpi


/-! ## Basic properties of ψ -/










/-! ## ψ rank bound and classification -/



/-! ## Parent-preservation of ψ (the boundary-parent fact) -/


private lemma walkUp_self_mem {poolSize : ℕ} (c : Component Q poolSize)
    (p : Fin c.arity) : ∀ fuel : ℕ, 0 < fuel → (c.rank p : ℕ) ∈ walkUp c fuel p := by
  intro fuel hfuel
  obtain ⟨n, hn⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  rw [hn, walkUp_succ]
  exact List.mem_cons_self


/-- The σ-chain-transport engine (the mirror of `hpsi_rankProfile_eq`): at a
    position whose whole parent-chain has rank `< k`, the MERGED transition
    component's rank profile at the ψσ-image slot EQUALS the old profile.
    Mechanism: the head rank is preserved identically — the survivor's group
    is a C1-singleton, so the merged entry carries the survivor's own rank,
    and the merged density below `k` holds — and the parent maps to the
    ψσ-image of the old parent (`hpsiσ_parent`), so the chain reproduces
    value by value.  The fuel induction peels one parent step at a time via
    `rankProfile_cons_parent`. -/
lemma hpsiσ_rankProfile_eq {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (h_val : ∀ (l : Fin c.arity), (c.rank l : ℕ) < k →
      ∀ v : ℕ, v < (c.rank l : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r))
    (hchain : ∀ v ∈ walkUp c c.arity j, v < k) :
    rankProfile (msComponentTransition nba c x σs hpos)
      (hpsiσ nba c x σs hpos k hdom j) = rankProfile c j := by
  have hlen := normalize_length (prune (step nba c x)).slice
  have hne : 0 < (prune (step nba c x)).slice.length := by omega
  -- the rank-preservation at an ARBITRARY position below k: the σ-transition
  -- entry at the ψσ-slot is the identity pipeline's at the survivor
  -- (`hpsiσ_trans_lt_k`), whose dense rank below k is the survivor's pruned
  -- rank (`normalize_dense_rank_eq_of_lt_k`, density from `h_val`) = the old rank
  have hrk : ∀ l : Fin c.arity, (c.rank l : ℕ) < k →
      ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom l) : ℕ) = (c.rank l : ℕ) := by
    intro l hl
    have hs := rc_survives_position nba c x k l hdom hl
    have hpr_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
        (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
        ((prune (step nba c x)).slice[a]'ha).r
          ≠ ((prune (step nba c x)).slice[b]'hb).r :=
      ranks_injective_of_map_nodup
        (prune_ranks_nodup (step nba c x) (step_ranks_nodup_gen nba c x))
    have hval_l : ∀ v : ℕ, v < ((prune (step nba c x)).slice[
        hs.choose]'hs.choose_spec.choose).r →
        v ∈ (prune (step nba c x)).slice.map (·.r) := by
      intro v hv
      have hrv : ((prune (step nba c x)).slice[hs.choose]'hs.choose_spec.choose).r
          = (c.rank l : ℕ) := by
        simpa only [List.get_eq_getElem] using rc_survivor_rank nba c x k hdom hl
      rw [hrv] at hv
      exact h_val l hl v hv
    have hdense := normalize_dense_rank_eq_of_lt_k (prune (step nba c x)).slice
      hpr_inj hs.choose hs.choose_spec.choose hval_l
    have hnorm : ((normalize (prune (step nba c x)).slice).get
        ⟨hs.choose, by rw [normalize_length]; exact hs.choose_spec.choose⟩).r
        = (c.rank l : ℕ) := by
      have hform : ((normalize (prune (step nba c x)).slice).get
          ⟨hs.choose, by rw [normalize_length]; exact hs.choose_spec.choose⟩).r
          = ((normalize (prune (step nba c x)).slice)[hs.choose]'
              (by rw [normalize_length]; exact hs.choose_spec.choose)).r := rfl
      rw [hform, hdense]
      simpa only [List.get_eq_getElem] using rc_survivor_rank nba c x k hdom hl
    have hrank_def : ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom l) : ℕ)
        = ((transSliceM nba c x σs hpos).get
          (hpsiσ nba c x σs hpos k hdom l)).r :=
      macroTransition_rank_eq_r nba ⟨poolSize, c⟩ x σs hpos _
    have hgetdefeq : ((transSliceM nba c x σs hpos).get
        (hpsiσ nba c x σs hpos k hdom l))
        = ((transSliceM nba c x σs hpos)[(hpsiσ nba c x σs hpos k hdom l : ℕ)]'
          (hpsiσ nba c x σs hpos k hdom l).isLt) := rfl
    have hset_part := (hpsiσ_trans_lt_k nba c x σs hpos k hdom hl (h_val l hl)).2
    rw [hrank_def, hgetdefeq, hset_part]
    exact hnorm
  -- the induction on the chain: peel one parent step at a time
  have main : ∀ (fuel : ℕ) (j' : Fin c.arity), c.arity ≤ (j' : ℕ) + fuel →
      (c.rank j' : ℕ) < k →
      (∀ v ∈ walkUp c c.arity j', v < k) →
      rankProfile (msComponentTransition nba c x σs hpos)
        (hpsiσ nba c x σs hpos k hdom j') = rankProfile c j' := by
    intro fuel
    induction fuel with
    | zero =>
      intro j' hle hjk' hch
      exfalso
      have hjlt : (j' : ℕ) < c.arity := j'.isLt
      omega
    | succ fuel ih =>
      intro j' hle hjk' hch
      by_cases hpar : c.parent j' = none
      · -- singleton: the ψσ-parent is none too, both profiles are [rank]
        have hpar_new := hpsiσ_parent nba c x σs hpos k hdom hjk'
          (h_val j' hjk') h_inj
        rw [hpar, Option.map_none] at hpar_new
        have h_old : rankProfile c j' = [(c.rank j' : ℕ)] := by
          change (walkUp c c.arity j').reverse = _
          have h1 : 0 < c.arity := c.arity_pos
          obtain ⟨n, hn⟩ : ∃ n, c.arity = n + 1 := ⟨c.arity - 1, by omega⟩
          rw [hn, walkUp_cons_none c n j' hpar]
          rfl
        have h_new : rankProfile (msComponentTransition nba c x σs hpos)
            (hpsiσ nba c x σs hpos k hdom j') =
            [((msComponentTransition nba c x σs hpos).rank
              (hpsiσ nba c x σs hpos k hdom j') : ℕ)] := by
          change (walkUp (msComponentTransition nba c x σs hpos)
            ((msComponentTransition nba c x σs hpos).arity)
            (hpsiσ nba c x σs hpos k hdom j')).reverse = _
          have h1 : 0 < (msComponentTransition nba c x σs hpos).arity :=
            (msComponentTransition nba c x σs hpos).arity_pos
          obtain ⟨n, hn⟩ : ∃ n, (msComponentTransition nba c x σs hpos).arity = n + 1 :=
            ⟨(msComponentTransition nba c x σs hpos).arity - 1, by omega⟩
          rw [hn, walkUp_cons_none (msComponentTransition nba c x σs hpos) n
            (hpsiσ nba c x σs hpos k hdom j') hpar_new]
          rfl
        rw [h_old, h_new, hrk j' hjk']
      · -- parent case: the chain of j' is rank j' :: (chain of p)
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists.mp hpar
        have hpar_eq : c.parent j' = some p := hp.symm
        have hpar_new := hpsiσ_parent nba c x σs hpos k hdom hjk'
          (h_val j' hjk') h_inj
        rw [hpar_eq] at hpar_new
        rw [Option.map_some] at hpar_new
        have hjp : (j' : ℕ) < (p : ℕ) := parent_right_of c hpar_eq
        have hjlt : (j' : ℕ) < c.arity := j'.isLt
        have hplt2 : (p : ℕ) < c.arity := p.isLt
        have hmem_p : (c.rank p : ℕ) ∈ walkUp c c.arity j' := by
          rw [show c.arity = (c.arity - 1) + 1 from by omega]
          rw [walkUp_succ, hpar_eq]
          simp only [ite_eq_left hjp]
          exact List.mem_cons_of_mem _
            (walkUp_self_mem c p (c.arity - 1) (by omega))
        have hpk : (c.rank p : ℕ) < k := hch _ hmem_p
        have hchain_p : ∀ v ∈ walkUp c c.arity p, v < k := by
          intro v hv
          have hv_j : v ∈ walkUp c c.arity j' := by
            rw [show c.arity = (c.arity - 1) + 1 from by omega]
            rw [walkUp_succ, hpar_eq]
            simp only [ite_eq_left hjp]
            refine List.mem_cons_of_mem _ ?_
            have hd : c.arity ≤ (p : ℕ) + (c.arity - 1) := by omega
            have hstep := walkUp_stable_ge c hd 1
            rw [show (c.arity - 1) + 1 = c.arity from by omega] at hstep
            rw [hstep]
            exact hv
          exact hch _ hv_j
        have hle_p : c.arity ≤ (p : ℕ) + fuel := by omega
        have ih_p := ih p hle_p hpk hchain_p
        have h_old : rankProfile c j' = rankProfile c p ++ [(c.rank j' : ℕ)] :=
          rankProfile_cons_parent c hpar_eq
        have h_new : rankProfile (msComponentTransition nba c x σs hpos)
            (hpsiσ nba c x σs hpos k hdom j')
            = rankProfile (msComponentTransition nba c x σs hpos)
                (hpsiσ nba c x σs hpos k hdom p)
              ++ [((msComponentTransition nba c x σs hpos).rank
                (hpsiσ nba c x σs hpos k hdom j') : ℕ)] :=
          rankProfile_cons_parent (msComponentTransition nba c x σs hpos) hpar_new
        rw [h_old, h_new, ih_p, hrk j' hjk']
  have hj_le : c.arity ≤ (j : ℕ) + c.arity := by omega
  exact main c.arity j hj_le hjk hchain
end LeanNbadet.Determinize.Soundness
