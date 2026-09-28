import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.MacroState
import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.MergeTheory
import LeanNbadet.Determinize.Normalize
import LeanNbadet.Determinize.PruneFacts
import LeanNbadet.Determinize.ComponentOf
import LeanNbadet.Determinize.Correctness.ProfileTheory
import LeanNbadet.Determinize.Correctness.RankTree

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
  poolSize : ℕ
  comp : Component Q poolSize

/-- Tree-preserving `macroTransition` (R4, WP-M): wraps `msComponentTransition`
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
    (`macroTransition` via `preSliceToComponent_normalize`). -/
lemma macroTransition_rank_eq_r (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length)
    (i : Fin (macroTransition nba ms x σ hpos).comp.arity) :
    ((macroTransition nba ms x σ hpos).comp.rank i : ℕ) =
      ((transSliceM nba ms.comp x σ hpos).get
        (i : Fin (transSliceM nba ms.comp x σ hpos).length)).r := by
  rfl


/-! ## The identity-strategy bridges (WP-M regression gate) -/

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

/-- The identity-strategy transition's pool is the pruned-normalized
    length. -/
lemma macroTransition_id_poolSize (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length) :
    (macroTransition nba ms x (identityMergeStrategy Q) hpos).poolSize
      = (normalize (prune (step nba ms.comp x)).slice).length := by
  simp only [macroTransition, transSliceM_identity]

/-- **The Muller–Schupp transition (the identity strategy, stated directly on
    the pruned-normalized slice):** the form the current soundness engine
    consumes — definitionally transparent (the rank is the slice's `.r`).
    Equals the σ-instantiated `macroTransition` at
    `σ := identityMergeStrategy` (the merge collapses by
    `mergeSlice_identity`).  The σ-general engine migration is WP-M M4. -/
noncomputable def macroTransitionMS (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length) :
    MacroStateAt Q :=
  ⟨(normalize (prune (step nba ms.comp x)).slice).length,
   preSliceToComponent_normalize (prune (step nba ms.comp x)).slice hpos
     (fun i => by
        have h_prune : ∀ e ∈ (prune (step nba ms.comp x)).slice, e.s.Nonempty :=
          prune_keeps_nonempty (step nba ms.comp x)
        exact normalize_keeps_nonempty _ h_prune _ (List.get_mem _ i))
     (fun i j hij => by
        have hps_pair := step_pairwise_disjoint nba ms.comp x
        have hpr_pair := prune_slice_pairwise_disjoint (step nba ms.comp x) hps_pair
        have hns_pair : (normalize (prune (step nba ms.comp x)).slice).Pairwise
            (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
          normalize_preserves_pairwise_s _ hpr_pair
        by_cases hlt : i < j
        · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair i j hlt
        · have hji : j < i := by omega
          exact Disjoint.symm
            ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair j i hji))⟩

/-- The Muller–Schupp transition's rank is the pruned-normalized slice's
    rank (definitionally — the form the engine consumes). -/
lemma macroTransitionMS_rank_eq_r (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length)
    (i : Fin (macroTransitionMS nba ms x hpos).comp.arity) :
    ((macroTransitionMS nba ms x hpos).comp.rank i : ℕ) =
      ((normalize (prune (step nba ms.comp x)).slice).get
        (i : Fin (normalize (prune (step nba ms.comp x)).slice).length)).r := by
  rfl

/-- The identity-strategy transition's arity is the pruned-normalized
    length (the Muller–Schupp bridge for the component's index space). -/
lemma macroTransition_id_arity (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length) :
    (macroTransition nba ms x (identityMergeStrategy Q) hpos).comp.arity
      = (normalize (prune (step nba ms.comp x)).slice).length := by
  have h1 : (macroTransition nba ms x (identityMergeStrategy Q) hpos).comp.arity
      = (transSliceM nba ms.comp x (identityMergeStrategy Q) hpos).length := rfl
  rw [h1, transSliceM_identity]

/-! ## The position map ψ (det:1482–1490) -/

/-- The transition component `c₁` obtained from `c` by consuming symbol `x`
    (the `ms.comp → ms₁.comp` step of the soundness argument). Its type
    mentions `hpos` in the pool size, following `macroTransition`.
    WP-M: the ψ-machinery runs on the IDENTITY pipeline (the current
    soundness engine); the σ-general slot-mapped variant is M4. -/
noncomputable def hpsiComponent {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    Component Q (normalize (prune (step nba c x)).slice).length := by
  have h_prune : ∀ e ∈ (prune (step nba c x)).slice, e.s.Nonempty :=
    prune_keeps_nonempty (step nba c x)
  have h_norm : ∀ e ∈ normalize (prune (step nba c x)).slice, e.s.Nonempty :=
    normalize_keeps_nonempty _ h_prune
  have hps_pair := step_pairwise_disjoint nba c x
  have hpr_pair := prune_slice_pairwise_disjoint (step nba c x) hps_pair
  have hns_pair : (normalize (prune (step nba c x)).slice).Pairwise
      (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
    normalize_preserves_pairwise_s _ hpr_pair
  exact preSliceToComponent_normalize (prune (step nba c x)).slice hpos
    (fun i => h_norm _ (List.get_mem _ i))
    (fun i j hij => by
      by_cases hlt : i < j
      · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair i j hlt
      · have hji : j < i := by omega
        exact Disjoint.symm
          ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair j i hji))

/-! ## The position map ψ (det:1482–1490) -/

/-- **The position map ψ** (det:1482–1490). For a `< k` position `j`, ψ j is the
    canonical surviving slot of `rightChild c j x` in the pruned slice (the
    `Classical.choose` of the survival statement); for `≥ k` positions the
    fallback is slot 0 (never used by the ANC correspondence).    Codomain:
    `Fin (ns.length)` with `ns = normalize (prune (step c x)).slice` — the same
    index space as `hpsiComponent`'s pool size (whose `hpos` re-appears here). -/
noncomputable def hpsi {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) :
    Fin c.arity → Fin (normalize (prune (step nba c x)).slice).length :=
  fun j =>
    if hjk : (c.rank j : ℕ) < k then
      have h_surv := rc_survives_position nba c x k j hdom hjk
      have h_len : h_surv.choose < (normalize (prune (step nba c x)).slice).length := by
        rw [normalize_length]; exact h_surv.choose_spec.choose
      ⟨h_surv.choose, h_len⟩
    else ⟨0, hpos⟩


/-! ## The σ-general position map ψσ (WP-M M4.4b) -/

/-- The strategy's merge spec for one pipeline step (named once so the
    σ-general ψ-statements stay short; defeq to the `σs.choose` application
    inside `transSliceM`/`msComponentTransition`). -/
noncomputable def stepMergeSpec {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length) :
    MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank :=
  σs.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
    (prune (step nba c x)).green hne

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
  rw [dif_pos hjk]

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

/-- **The σ-component's `< k` rank ordering mirrors the old component's**
    (the engine's `h_norm_lt_iff` under merge): for `< k` positions the
    merged-normalized ranks order exactly as the old ranks — the σ-ranks at
    the ψσ-image slots EQUAL the identity pipeline's dense ranks (the count
    equality), and the identity dense ordering mirrors the pruned rank
    ordering (`normalize_rank_lt_iff`). -/
lemma hpsiσ_trans_lt_k_rank_lt_iff {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j₁ j₂ : Fin c.arity} (hj₁ : (c.rank j₁ : ℕ) < k) (hj₂ : (c.rank j₂ : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (c.rank j₁ : ℕ) ∨ v < (c.rank j₂ : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r))
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r) :
    ((transSliceM nba c x σs hpos).get (hpsiσ nba c x σs hpos k hdom j₁)).r
      < ((transSliceM nba c x σs hpos).get (hpsiσ nba c x σs hpos k hdom j₂)).r
    ↔ (c.rank j₁ : ℕ) < (c.rank j₂ : ℕ) := by
  have hs₁ := (rc_survives_position nba c x k j₁ hdom hj₁).choose_spec.choose
  have hs₂ := (rc_survives_position nba c x k j₂ hdom hj₂).choose_spec.choose
  -- the σ-ranks equal the identity dense ranks at the survivors
  have hq₁ : ∀ v : ℕ, v < (c.rank j₁ : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r) := fun v hv => h_val v (Or.inl hv)
  have hq₂ : ∀ v : ℕ, v < (c.rank j₂ : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r) := fun v hv => h_val v (Or.inr hv)
  have hr₁ := (hpsiσ_trans_lt_k nba c x σs hpos k hdom hj₁ hq₁).2
  have hr₂ := (hpsiσ_trans_lt_k nba c x σs hpos k hdom hj₂ hq₂).2
  -- the identity dense ordering mirrors the pruned rank ordering
  have hiff := normalize_rank_lt_iff (prune (step nba c x)).slice
    (rc_survives_position nba c x k j₁ hdom hj₁).choose
    (rc_survives_position nba c x k j₂ hdom hj₂).choose hs₁ hs₂ h_inj
  -- the get/getElem bridges (rfl)
  have hng1 : ((normalize (prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j₁ hdom hj₁).choose,
        by rw [normalize_length]; exact hs₁⟩).r
      = ((normalize (prune (step nba c x)).slice)[
        (rc_survives_position nba c x k j₁ hdom hj₁).choose]'
        (by rw [normalize_length]; exact hs₁)).r := rfl
  have hng2 : ((normalize (prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j₂ hdom hj₂).choose,
        by rw [normalize_length]; exact hs₂⟩).r
      = ((normalize (prune (step nba c x)).slice)[
        (rc_survives_position nba c x k j₂ hdom hj₂).choose]'
        (by rw [normalize_length]; exact hs₂)).r := rfl
  have hpg1 : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j₁ hdom hj₁).choose, hs₁⟩).r
      = ((prune (step nba c x)).slice[
        (rc_survives_position nba c x k j₁ hdom hj₁).choose]'hs₁).r := rfl
  have hpg2 : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j₂ hdom hj₂).choose, hs₂⟩).r
      = ((prune (step nba c x)).slice[
        (rc_survives_position nba c x k j₂ hdom hj₂).choose]'hs₂).r := rfl
  -- the get ↔ getElem bridges for the σ-rank terms (the elaborated form of
  -- hpsiσ_trans_lt_k's rank components is the getElem form)
  have hbr1 : ((transSliceM nba c x σs hpos).get
      (hpsiσ nba c x σs hpos k hdom j₁)).r
      = ((transSliceM nba c x σs hpos)[(hpsiσ nba c x σs hpos k hdom j₁ : ℕ)]'
        (hpsiσ nba c x σs hpos k hdom j₁).isLt).r := rfl
  have hbr2 : ((transSliceM nba c x σs hpos).get
      (hpsiσ nba c x σs hpos k hdom j₂)).r
      = ((transSliceM nba c x σs hpos)[(hpsiσ nba c x σs hpos k hdom j₂ : ℕ)]'
        (hpsiσ nba c x σs hpos k hdom j₂).isLt).r := rfl
  -- the identity rank-ordering fact, in the get-form (one iff bridge)
  have hiffg : (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j₁ hdom hj₁).choose, hs₁⟩).r
      < (((prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j₂ hdom hj₂).choose, hs₂⟩).r
      ↔ ((normalize (prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j₁ hdom hj₁).choose,
        by rw [normalize_length]; exact hs₁⟩).r
      < ((normalize (prune (step nba c x)).slice).get
      ⟨(rc_survives_position nba c x k j₂ hdom hj₂).choose,
        by rw [normalize_length]; exact hs₂⟩).r := by
    rw [hpg1, hpg2, hiff, hng1, hng2]
  constructor
  · intro hlt
    rw [hbr1, hbr2, hr₁, hr₂] at hlt
    have hps := hiffg.mpr hlt
    rw [rc_survivor_rank nba c x k hdom hj₁,
      rc_survivor_rank nba c x k hdom hj₂] at hps
    exact hps
  · intro hlt
    have hps : (((prune (step nba c x)).slice).get
        ⟨(rc_survives_position nba c x k j₁ hdom hj₁).choose, hs₁⟩).r
        < (((prune (step nba c x)).slice).get
        ⟨(rc_survives_position nba c x k j₂ hdom hj₂).choose, hs₂⟩).r := by
      rw [rc_survivor_rank nba c x k hdom hj₁,
        rc_survivor_rank nba c x k hdom hj₂]
      exact hlt
    have hns := hiffg.mp hps
    rw [hbr1, hr₁, hbr2, hr₂]
    exact hns

/-- **The σ-component's `< k` rank preorder mirrors the old component's**
    (the engine's `h_norm_le_iff` under merge): the ≤-companion of
    `hpsiσ_trans_lt_k_rank_lt_iff`, by trichotomy. -/
lemma hpsiσ_trans_lt_k_rank_le_iff {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j₁ j₂ : Fin c.arity} (hj₁ : (c.rank j₁ : ℕ) < k) (hj₂ : (c.rank j₂ : ℕ) < k)
    (h_val : ∀ v : ℕ, v < (c.rank j₁ : ℕ) ∨ v < (c.rank j₂ : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r))
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r) :
    ((transSliceM nba c x σs hpos).get (hpsiσ nba c x σs hpos k hdom j₁)).r
      ≤ ((transSliceM nba c x σs hpos).get (hpsiσ nba c x σs hpos k hdom j₂)).r
    ↔ (c.rank j₁ : ℕ) ≤ (c.rank j₂ : ℕ) := by
  constructor
  · intro hle
    by_contra hcon
    have hlt := (hpsiσ_trans_lt_k_rank_lt_iff nba c x σs hpos k hdom hj₂ hj₁
      (fun v hv => h_val v (Or.symm hv)) h_inj).mpr (by omega)
    omega
  · intro hle
    by_contra hcon
    have hlt := (hpsiσ_trans_lt_k_rank_lt_iff nba c x σs hpos k hdom hj₂ hj₁
      (fun v hv => h_val v (Or.symm hv)) h_inj).mp (by omega)
    omega
/-- **The ψσ count-identity (the slot-map image of the position-count):**
    the σ-slot of a `< k` position is the slot-map image of the canonical
    survivor index `#(nonempty in ps.take (2j+1))` — the composition of
    `hpsiσ_val` with `prune_slice_slot_eq_filter_count`.  This is the
    σ-version of the engine's `hψ_sigma` count machinery, feeding the
    `hcount_mono` position-count arguments. -/
lemma hpsiσ_val_count {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (σs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (hm : (((step nba c x).take (2*(j:ℕ)+1)).filter
      (·.s.Nonempty)).length < (prune (step nba c x)).slice.length) :
    (hpsiσ nba c x σs hpos k hdom j).val =
      (stepMergeSpec nba c x σs
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)).grp
        ⟨(((step nba c x).take (2*(j:ℕ)+1)).filter (·.s.Nonempty)).length, hm⟩ := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice; omega
  have hj := hpsiσ_val nba c x σs hpos k hdom hjk
  have hsurv := rc_survives_position nba c x k j hdom hjk
  obtain ⟨h2j1, hstep_rc⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_rightChild nba c x j)
  have hstep_get : (step nba c x)[2*(j:ℕ)+1]'h2j1
      = ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ := hstep_rc
  have hsurv_count := prune_slice_slot_eq_filter_count (step nba c x)
    (step_pairwise_disjoint nba c x)
    (2*(j:ℕ)+1) h2j1
    (by
      rw [hstep_get]
      refine nonempty_of_rank_lt_domRank (step nba c x)
        ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ ?_ ?_
      · exact rightChild_rank_is_original nba c j x
      · simp; exact hjk.trans_le hdom)
    hsurv.choose hsurv.choose_spec.choose
    (by rw [hstep_get]; exact (hsurv.choose_spec.choose_spec.1).trans (by simp))
  -- the ψσ value is the slot-map image of the survivor (hpsiσ_val); the
  -- survivor is the count; transport through the plain grp function by
  -- Fin.ext (no motives)
  rw [hj]
  refine congrArg (fun f => (stepMergeSpec nba c x σs
    (by have hlen := normalize_length (prune (step nba c x)).slice; omega)).grp f) ?_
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
      have h_j_lt_m : (j : ℕ) < m := by
        by_contra hne_jm
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
        · have := hpsiσ_pos_lt nba c x σs hpos k hdom m j hm_lt_k hjk hmlt
          omega
        · have hmj : m = j := Fin.ext hmeq
          subst hmj
          omega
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
        have h_j_lt_m : (j : ℕ) < m := by
          by_contra hne_jm
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
          · have := hpsiσ_pos_lt nba c x σs hpos k hdom m j hm_lt_k hjk hmlt
            omega
          · have hmj : m = j := Fin.ext hmeq
            subst hmj
            omega
        have h_m_lt_q : m < q := by
          by_contra hne_mq
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_mq) with hqlt | hmeq
          · have := hpsiσ_pos_lt nba c x σs hpos k hdom q m hq_lt_k hm_lt_k hqlt
            omega
          · have hqm : q = m := Fin.ext hmeq
            subst hqm
            omega
        have hn := Fin.le_def.mp (parent_interval c hpar_eq h_j_lt_m h_m_lt_q)
        omega
      · -- fresh: poolSize ≤ merged(k') < c.rank j < poolSize
        have hlt_pool : (c.rank j : ℕ) < poolSize := (c.rank j).isLt
        omega
    exact parent_eq_some (msComponentTransition nba c x σs hpos) h_psi_lt
      (Fin.lt_def.mpr h_rk_q_lt_j) hmin

/-! ## The ≥k survivor floor (WP-1 foundation) -/

/-- **The parent-corridor window bound (M4.4c G1):** every step entry strictly
    between `J ≥ 2p` and the parent entry `2q+1` has rank `≥ rank p` — the
    left-child entries in the window carry fresh ranks `poolSize + · > rank p`
    and the right-child entries carry `rank(j/2)` with `p < j/2 < q`, so
    `parent_interval` applies. -/
lemma stepWindow_rank_ge {poolSize : ℕ}
    [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol)
    {p q : Fin c.arity} (hpar : c.parent p = some q) (J : ℕ)
    (hJp : 2*(p : ℕ) ≤ J) :
    ∀ (j : ℕ), J < j → j < 2*(q : ℕ)+1 → ∀ (hj : j < (step nba c x).length),
    (c.rank p : ℕ) ≤ ((step nba c x)[j]'hj).r := by
  intro j hJj hjq hj
  have hpool_p : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
  rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
  · -- even: j = 2*(j/2), the LC(j/2) entry, rank poolSize + j/2 > rank p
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
  · -- odd: j = 2*(j/2) + 1, the RC(j/2) entry, rank = rank (j/2) ≥ rank p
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

/-- **Survivor rank floor (det:1476–1478 "no < k red/green"), hardened
    (M4.4c):** if a step entry `e₀` with nonempty set and rank `≥ k` survives
    `prune` at slot `m` (same set), then its normalized rank is `≥ k`.
    NO old-component density assumption: the ≥k lift consumes the
    quiet-values fact about the pruned slice directly
    (`normalize_rank_ge_of_quiet`).  *Proof:* the surviving rank is either
    `e₀.r` (≥ k) or a consolidated rank ≠ `e₀.r` — the latter is green, hence
    `≥ domRank ≥ k` (`consolidated_green_floor`). -/
lemma prune_survivor_rank_ge {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (hquiet : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (e₀ : PreEntry Q) (he₀ : e₀ ∈ step nba c x) (hne₀ : e₀.s.Nonempty)
    (hk₀ : k ≤ e₀.r)
    (m : ℕ) (hm : m < (prune (step nba c x)).slice.length)
    (hm_s : ((prune (step nba c x)).slice[m]'hm).s = e₀.s) :
    k ≤ ((normalize (prune (step nba c x)).slice)[m]'
      (by rw [normalize_length]; exact hm)).r := by
  -- Step-level uniqueness: entries of `step` with equal nonempty sets are equal.
  have hunique : ∀ e' ∈ step nba c x, e'.s = e₀.s → e'.r = e₀.r := by
    intro e' he' hs'
    exact (congrArg PreEntry.r (pairwise_set_entry_eq (step nba c x)
      (step_pairwise_disjoint nba c x) e₀ e' he₀ he' hne₀ hs'.symm)).symm
  -- The pruned rank is e₀.r or green (≥ domRank).
  have h_pr_ge : k ≤ ((prune (step nba c x)).slice[m]'hm).r := by
    by_cases hr_eq : ((prune (step nba c x)).slice[m]'hm).r = e₀.r
    · rw [hr_eq]; exact hk₀
    · exact hdom.trans (consolidated_green_floor (step nba c x) e₀ he₀ hne₀ hunique
        ((prune (step nba c x)).slice[m]'hm) (List.getElem_mem hm) hm_s hr_eq)
  -- the ≥k lift via the quiet values (the hardened, density-free core)
  have hps_nodup : ((step nba c x).map (·.r)).Nodup := step_ranks_nodup_gen nba c x
  have hpr_nodup : (((prune (step nba c x)).slice).map (·.r)).Nodup :=
    prune_ranks_nodup (step nba c x) hps_nodup
  have h_inj := ranks_injective_of_map_nodup hpr_nodup
  exact normalize_rank_ge_of_quiet (prune (step nba c x)).slice h_inj k m hm hquiet h_pr_ge

/-! ## Basic properties of ψ -/

/-- ψ j at a `< k` position equals the `rc_survives_position` witness index:
    the definitional core of the ψ family. -/
lemma hpsi_val {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    (hpsi nba c x hpos k hdom j).val =
      (rc_survives_position nba c x k j hdom hjk).choose := by
  unfold hpsi
  rw [dif_pos hjk]

/-- Slot bound: `(hpsi … j).val < (normalize (prune …)).slice.length`. -/
lemma hpsi_pr_lt {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    (hpsi nba c x hpos k hdom j).val <
      (prune (step nba c x)).slice.length := by
  rw [hpsi_val nba c x hpos k hdom hjk]
  exact (rc_survives_position nba c x k j hdom hjk).choose_spec.choose

/-- **Reusable slot transport:** the ψ slot entry EQUALS the witness slot
    entry (same ℕ index via `hpsi_val`; the getElem bound proofs are
    proof-irrelevant). Central workhorse of the ψ family. -/
lemma hpsi_slot_eq {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (j : Fin c.arity) (hjk : (c.rank j : ℕ) < k) :
    ((prune (step nba c x)).slice[
        (hpsi nba c x hpos k hdom j).val]'(hpsi_pr_lt nba c x hpos k hdom hjk)) =
      ((prune (step nba c x)).slice[
        (rc_survives_position nba c x k j hdom hjk).choose]'
        (rc_survives_position nba c x k j hdom hjk).choose_spec.choose) :=
  congrArg (fun i => (prune (step nba c x)).slice.get
    (i : Fin (prune (step nba c x)).slice.length))
    (Fin.ext (hpsi_val nba c x hpos k hdom hjk))


lemma hpsi_s {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    ((prune (step nba c x)).slice[
        (hpsi nba c x hpos k hdom j).val]'(hpsi_pr_lt nba c x hpos k hdom hjk)).s
      = rightChild nba c j x := by
  rw [hpsi_slot_eq nba c x hpos k hdom j hjk]
  exact (rc_survives_position nba c x k j hdom hjk).choose_spec.choose_spec.1

/-- The surviving slot of ψ j has rank EXACTLY `c.rank j` (det:1488–1490,
    "no < k red/green": ranks below domRank are never consolidated). -/
lemma hpsi_r_exact {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    ((prune (step nba c x)).slice[
        (hpsi nba c x hpos k hdom j).val]'(hpsi_pr_lt nba c x hpos k hdom hjk)).r
      = (c.rank j : ℕ) := by
  obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
    rc_survives_position_exact nba c x k j hdom hjk
  have hinj := prune_slice_set_injective (step nba c x)
    (step_pairwise_disjoint nba c x)
  have h_psi_s := hpsi_s nba c x hpos k hdom hjk
  have h_eq_pos : (hpsi nba c x hpos k hdom j).val = idx :=
    hinj (hpsi nba c x hpos k hdom j).val idx
      (hpsi_pr_lt nba c x hpos k hdom hjk) hidx
      (h_psi_s.trans hidx_s.symm)
  -- The ψ slot equals the exact-position slot (same ℕ index, proof-irrelevant
  -- bounds) — hpsi_slot_eq-style congrArg transport:
  have h_entry : ((prune (step nba c x)).slice.get
      (⟨(hpsi nba c x hpos k hdom j).val, hpsi_pr_lt nba c x hpos k hdom hjk⟩ :
      Fin (prune (step nba c x)).slice.length)) =
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩) :=
    congrArg (prune (step nba c x)).slice.get (Fin.ext h_eq_pos)
  have : ((prune (step nba c x)).slice[(
      hpsi nba c x hpos k hdom j).val]'(hpsi_pr_lt nba c x hpos k hdom hjk)).r =
      ((prune (step nba c x)).slice[idx]'hidx).r := by
    calc ((prune (step nba c x)).slice[(
        hpsi nba c x hpos k hdom j).val]'(hpsi_pr_lt nba c x hpos k hdom hjk)).r
        = (((prune (step nba c x)).slice.get
            (⟨(hpsi nba c x hpos k hdom j).val, hpsi_pr_lt nba c x hpos k hdom hjk⟩ :
            Fin (prune (step nba c x)).slice.length))).r := rfl
      _ = (((prune (step nba c x)).slice.get ⟨idx, hidx⟩)).r :=
          by rw [h_entry]
      _ = ((prune (step nba c x)).slice[idx]'hidx).r := rfl
  rw [this]
  exact hidx_r

/-- ψ is order-preserving on `< k` positions (via `rc_pos_monotone`). -/
lemma hpsi_pos_lt {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    {j₁ j₂ : Fin c.arity} (hj₁ : (c.rank j₁ : ℕ) < k)
    (hj₂ : (c.rank j₂ : ℕ) < k) (hjj : (j₁ : ℕ) < (j₂ : ℕ)) :
    (hpsi nba c x hpos k hdom j₁ : ℕ) < (hpsi nba c x hpos k hdom j₂ : ℕ) :=
  rc_pos_monotone nba c x k hdom j₁ j₂ hj₁ hj₂ hjj
    (hpsi nba c x hpos k hdom j₁).val (hpsi_pr_lt nba c x hpos k hdom hj₁)
    (hpsi_s nba c x hpos k hdom hj₁)
    (hpsi nba c x hpos k hdom j₂).val (hpsi_pr_lt nba c x hpos k hdom hj₂)
    (hpsi_s nba c x hpos k hdom hj₂)



/-! ## ψ rank bound and classification -/

/-- Dense-rank bound: `rank c₁ (ψ j) ≤ rank c j` for `< k` j (det:1482–1490).
    This is the standalone `h_ψ_rank` from `hmono_step`. -/
lemma hpsi_rank {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    ((hpsiComponent nba c x hpos).rank
      (hpsi nba c x hpos k hdom j) : ℕ) ≤ (c.rank j : ℕ) := by
  have h_surv := rc_survives_position nba c x k j hdom hjk
  have h_val := hpsi_val nba c x hpos k hdom hjk
  -- comp-rank = ns-rank (rfl fact):
  have h_rank_def : ((hpsiComponent nba c x hpos).rank
      (hpsi nba c x hpos k hdom j) : ℕ) =
      ((normalize (prune (step nba c x)).slice).get
        (hpsi nba c x hpos k hdom j : Fin
          (normalize (prune (step nba c x)).slice).length)).r :=
    (by set_option maxHeartbeats 800000 in rfl)
  rw [h_rank_def]
  -- ns-rank ≤ pr-rank at the same index (defeq Fin bounds):
  have h_norm_le : ((normalize (prune (step nba c x)).slice).get
        (hpsi nba c x hpos k hdom j : Fin
          (normalize (prune (step nba c x)).slice).length)).r ≤
      ((prune (step nba c x)).slice[
        (hpsi nba c x hpos k hdom j).val]'(hpsi_pr_lt nba c x hpos k hdom hjk)).r := by
    have h1 := normalize_dense_rank_le (prune (step nba c x)).slice
      (hpsi nba c x hpos k hdom j).val (hpsi_pr_lt nba c x hpos k hdom hjk) h_inj
    convert h1 using 1; rfl
  -- pr-rank ≤ c.rank j (transport via hpsi_slot_eq):
  have h_pr_le : ((prune (step nba c x)).slice[
        (hpsi nba c x hpos k hdom j).val]'(hpsi_pr_lt nba c x hpos k hdom hjk)).r
        ≤ (c.rank j : ℕ) := by
    rw [hpsi_slot_eq nba c x hpos k hdom j hjk]
    exact h_surv.choose_spec.choose_spec.2
  exact Nat.le_trans h_norm_le h_pr_le

/-- Rank bound for an ARBITRARY target component `c₁` whose ranks agree with
    the normalize slice, applied to an arbitrary position map `ψ` whose value
    at `j` is the canonical witness index. This is the interface that
    `hmono_step`'s locally-defined ψ needs: no Fin gymnastics for the caller —
    the `h_psi_val` hypothesis is exactly what the local ψ satisfies by
    `unfold ψ; rw [dif_pos]`. -/
lemma hpsi_rank_gen {poolSize poolSize₁ : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (c₁ : Component Q poolSize₁)
    (_hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (hc1_arity : c₁.arity = (normalize (prune (step nba c x)).slice).length)
    (hc1_rank_get : ∀ (i : Fin c₁.arity),
      (c₁.rank i : ℕ) =
      ((normalize (prune (step nba c x)).slice).get
        (⟨i.val, by have := hc1_arity; omega⟩ :
        Fin (normalize (prune (step nba c x)).slice).length)).r)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k)
    (ψ : Fin c.arity → Fin c₁.arity)
    (h_psi_val : (ψ j).val =
      (rc_survives_position nba c x k j hdom hjk).choose) :
    (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ) := by
  have h_surv := rc_survives_position nba c x k j hdom hjk
  have h_len_ns : h_surv.choose <
      (normalize (prune (step nba c x)).slice).length := by
    rw [normalize_length]; exact h_surv.choose_spec.choose
  have h_len_c1 : h_surv.choose < c₁.arity := by
    rw [hc1_arity]; exact h_len_ns
  have h_rank_def := hc1_rank_get (⟨h_surv.choose, h_len_c1⟩ : Fin c₁.arity)
  simp only [List.get_eq_getElem] at h_rank_def
  have h_norm_le : ((normalize (prune (step nba c x)).slice)[h_surv.choose]'h_len_ns).r ≤
      ((prune (step nba c x)).slice[h_surv.choose]'h_surv.choose_spec.choose).r := by
    have h1 := normalize_dense_rank_le (prune (step nba c x)).slice
      h_surv.choose h_surv.choose_spec.choose h_inj
    convert h1 using 1
  have h_pr_le : ((prune (step nba c x)).slice[h_surv.choose]'
      h_surv.choose_spec.choose).r ≤ (c.rank j : ℕ) :=
    h_surv.choose_spec.choose_spec.2
  have h_psi_fin : (⟨(ψ j).val, by have := hc1_arity; omega⟩ :
      Fin (normalize (prune (step nba c x)).slice).length) =
      (⟨h_surv.choose, h_len_ns⟩ :
      Fin (normalize (prune (step nba c x)).slice).length) := Fin.ext h_psi_val
  have h_psi_wit : ((normalize (prune (step nba c x)).slice).get
      (⟨(ψ j).val, by have := hc1_arity; omega⟩ :
      Fin (normalize (prune (step nba c x)).slice).length)) =
      ((normalize (prune (step nba c x)).slice).get
      (⟨h_surv.choose, h_len_ns⟩ :
      Fin (normalize (prune (step nba c x)).slice).length)) :=
    congrArg ((normalize (prune (step nba c x)).slice).get) h_psi_fin
  -- c₁.rank (ψ j) = c₁.rank (witness Fin) — equal Fins (same ℕ, proof-irrel):
  have h_psi_fin : (ψ j) = (⟨h_surv.choose, h_len_c1⟩ : Fin c₁.arity) := by
    apply Fin.ext
    exact h_psi_val
  have h_rank_wit : ((c₁.rank (ψ j) : ℕ)) =
      ((c₁.rank (⟨h_surv.choose, h_len_c1⟩ : Fin c₁.arity) : ℕ)) :=
    congrArg (fun i => (c₁.rank i : ℕ)) h_psi_fin
  -- ns-rank ≤ pr-rank at the witness index (defeq Fin-bound bridging):
  have h_norm_le : ((normalize (prune (step nba c x)).slice).get
      (⟨h_surv.choose, h_len_ns⟩ :
      Fin (normalize (prune (step nba c x)).slice).length)).r ≤
      ((prune (step nba c x)).slice[h_surv.choose]'h_surv.choose_spec.choose).r := by
    have h1 := normalize_dense_rank_le (prune (step nba c x)).slice
      h_surv.choose h_surv.choose_spec.choose h_inj
    convert h1 using 1; rfl
  -- pr-rank ≤ c.rank j (survival bound):
  have h_pr_le : ((prune (step nba c x)).slice[h_surv.choose]'
      h_surv.choose_spec.choose).r ≤ (c.rank j : ℕ) :=
    h_surv.choose_spec.choose_spec.2
  calc (c₁.rank (ψ j) : ℕ)
      = ((normalize (prune (step nba c x)).slice).get
          (⟨h_surv.choose, h_len_ns⟩ :
          Fin (normalize (prune (step nba c x)).slice).length)).r := by
        rw [h_rank_wit]
        exact h_rank_def
    _ ≤ ((prune (step nba c x)).slice[h_surv.choose]'h_surv.choose_spec.choose).r :=
        h_norm_le
    _ ≤ (c.rank j : ℕ) := h_pr_le

/-! ## Parent-preservation of ψ (the boundary-parent fact) -/

/-- **Parent-preservation of the ψ-map:** for a position `j` with rank `< k`,
    the parent of `ψ j` in the transition component is `ψ` of the parent of `j`
    (the `< k` region of the rank tree is transplanted exactly). This is the
    engine of the ≥k seam's Case A (boundary-parent fact) and of the ANC
    chain (`cross_component_profileLEk_chain`). -/
lemma hpsi_parent {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    {j : Fin c.arity} (hjk : (c.rank j : ℕ) < k) :
    (hpsiComponent nba c x hpos).parent (hpsi nba c x hpos k hdom j)
      = Option.map (hpsi nba c x hpos k hdom) (c.parent j) := by
  set pr := prune (step nba c x) with hpr
  set ns := normalize pr.slice with hns
  -- the transition component's arity IS the ns length, which is the pruned length
  have hns_eq : (hpsiComponent nba c x hpos).arity = pr.slice.length := by
    rw [show (hpsiComponent nba c x hpos).arity = ns.length from rfl, normalize_length]
  -- the transition component's rank is the ns rank at the same index
  -- (hpsiComponent is preSliceToComponent of the pruned-normalized slice —
  -- its rank IS the slice's rank, definitionally)
  have h_rank_def : ∀ (i' : Fin (hpsiComponent nba c x hpos).arity),
      ((hpsiComponent nba c x hpos).rank i' : ℕ) =
      ((normalize (prune (step nba c x)).slice).get
        (i' : Fin (normalize (prune (step nba c x)).slice).length)).r := by
    intro i'
    rfl
  -- every pruned rank < k is EITHER an old right-child rank OR a fresh
  -- left-child rank (>= poolSize) — bookkeeping fact B3; no poolSize bound,
  -- so this holds in the small-arity regime too.
  have h_classify : ∀ (z : ℕ) (hz : z < pr.slice.length),
      (pr.slice[z]'hz).r < k →
      (∃ m : Fin c.arity, (pr.slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ (pr.slice[z]'hz).r := by
    intro z hz hr_z
    exact pruned_lt_domRank_origin nba c x k hdom _
      (List.mem_map.mpr ⟨pr.slice[z]'hz, List.getElem_mem hz, rfl⟩) hr_z
  -- ns-rank order ↔ pruned-rank order (both directions, on component ranks)
  have h_norm_lt_iff : ∀ (a b : Fin (hpsiComponent nba c x hpos).arity),
      (pr.slice[a.val]'(normalize_length pr.slice ▸ a.isLt)).r < (pr.slice[b.val]'(normalize_length pr.slice ▸ b.isLt)).r ↔
      ((hpsiComponent nba c x hpos).rank a : ℕ) < ((hpsiComponent nba c x hpos).rank b : ℕ) := by
    intro a b
    have ha : a.val < pr.slice.length := hns_eq ▸ a.isLt
    have hb : b.val < pr.slice.length := hns_eq ▸ b.isLt
    have hns_a : a.val < ns.length := a.isLt
    have hns_b : b.val < ns.length := b.isLt
    have ha_rk : ((hpsiComponent nba c x hpos).rank a : ℕ) = (ns.get ⟨a.val, hns_a⟩).r :=
      h_rank_def a
    have hb_rk : ((hpsiComponent nba c x hpos).rank b : ℕ) = (ns.get ⟨b.val, hns_b⟩).r :=
      h_rank_def b
    constructor
    · intro hlt
      have h : (ns.get ⟨a.val, hns_a⟩).r < (ns.get ⟨b.val, hns_b⟩).r :=
        (normalize_rank_lt_iff pr.slice a.val b.val ha hb h_inj).mp hlt
      omega
    · intro hlt
      have h : (ns.get ⟨a.val, hns_a⟩).r < (ns.get ⟨b.val, hns_b⟩).r := by omega
      exact (normalize_rank_lt_iff pr.slice a.val b.val ha hb h_inj).mpr h
  have h_norm_le_iff : ∀ (a b : Fin (hpsiComponent nba c x hpos).arity),
      (pr.slice[a.val]'(normalize_length pr.slice ▸ a.isLt)).r ≤ (pr.slice[b.val]'(normalize_length pr.slice ▸ b.isLt)).r ↔
      ((hpsiComponent nba c x hpos).rank a : ℕ) ≤ ((hpsiComponent nba c x hpos).rank b : ℕ) := by
    intro a b
    have ha : a.val < pr.slice.length := hns_eq ▸ a.isLt
    have hb : b.val < pr.slice.length := hns_eq ▸ b.isLt
    have hns_a : a.val < ns.length := a.isLt
    have hns_b : b.val < ns.length := b.isLt
    have ha_rk : ((hpsiComponent nba c x hpos).rank a : ℕ) = (ns.get ⟨a.val, hns_a⟩).r :=
      h_rank_def a
    have hb_rk : ((hpsiComponent nba c x hpos).rank b : ℕ) = (ns.get ⟨b.val, hns_b⟩).r :=
      h_rank_def b
    constructor
    · intro hle
      have h : (ns.get ⟨a.val, hns_a⟩).r ≤ (ns.get ⟨b.val, hns_b⟩).r :=
        (normalize_rank_le_iff pr.slice a.val b.val ha hb h_inj).mp hle
      omega
    · intro hle
      have h : (ns.get ⟨a.val, hns_a⟩).r ≤ (ns.get ⟨b.val, hns_b⟩).r := by omega
      exact (normalize_rank_le_iff pr.slice a.val b.val ha hb h_inj).mpr h
  -- shorthands for the ψ facts
  have h_ψ_rank : ∀ j', (c.rank j' : ℕ) < k →
      ((hpsiComponent nba c x hpos).rank (hpsi nba c x hpos k hdom j') : ℕ) ≤ (c.rank j' : ℕ) :=
    fun j' hj' => hpsi_rank nba c x hpos k hdom h_inj hj'
  have h_ψ_pr_lt : ∀ j', (c.rank j' : ℕ) < k →
      (hpsi nba c x hpos k hdom j').val < pr.slice.length :=
    fun j' hj' => hpsi_pr_lt nba c x hpos k hdom hj'
  have h_ψ_r_exact : ∀ j' (hj' : (c.rank j' : ℕ) < k),
      (pr.slice[(hpsi nba c x hpos k hdom j').val]'(h_ψ_pr_lt j' hj')).r = (c.rank j' : ℕ) :=
    fun j' hj' => hpsi_r_exact nba c x hpos k hdom hj'
  have h_ψ_pos_lt : ∀ j₁ j₂, (c.rank j₁ : ℕ) < k → (c.rank j₂ : ℕ) < k →
      (j₁ : ℕ) < (j₂ : ℕ) →
      ((hpsi nba c x hpos k hdom j₁ : Fin (hpsiComponent nba c x hpos).arity) : ℕ)
        < ((hpsi nba c x hpos k hdom j₂ : Fin (hpsiComponent nba c x hpos).arity) : ℕ) :=
    fun j₁ j₂ hj₁ hj₂ hjj => hpsi_pos_lt nba c x hpos k hdom hj₁ hj₂ hjj
  by_cases hpar : c.parent j = none
  · -- None case: no smaller rank to the right of j in c
    rw [hpar, Option.map_none]
    by_contra hne
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne
    have hz'_eq : (hpsiComponent nba c x hpos).parent
        (hpsi nba c x hpos k hdom j) = some z' := hz'.symm
    have h_psi_lt_z : ((hpsi nba c x hpos k hdom j : Fin (hpsiComponent nba c x hpos).arity) : ℕ)
        < (z' : ℕ) := parent_right_of _ hz'_eq
    have h_rk_z_lt : ((hpsiComponent nba c x hpos).rank z' : ℕ)
        < ((hpsiComponent nba c x hpos).rank (hpsi nba c x hpos k hdom j) : ℕ) :=
      parent_rank_lt _ hz'_eq
    have h_rk_z_lt_k : ((hpsiComponent nba c x hpos).rank z' : ℕ) < k := by
      have h2 := h_ψ_rank j hjk
      omega
    have hz'_pr : (z' : ℕ) < pr.slice.length := hns_eq ▸ z'.isLt
    have h_pr_z_lt_k : (pr.slice[(z' : ℕ)]'hz'_pr).r < k := by
      have hlt : (pr.slice[(z' : ℕ)]'hz'_pr).r
          < (pr.slice[(hpsi nba c x hpos k hdom j).val]'(h_ψ_pr_lt j hjk)).r :=
        (h_norm_lt_iff z' _).mpr h_rk_z_lt
      rw [h_ψ_r_exact j hjk] at hlt
      omega
    -- The low pruned rank at slot z' exceeds c.rank j either way:
    -- old case: z' is the ψ-slot of an old position m right of j, and
    --   parent_none_no_smaller forces c.rank j ≤ c.rank m = pr[z'].r;
    -- fresh case: pr[z'].r ≥ poolSize > c.rank j (Fin bound).
    have hns : (c.rank j : ℕ) ≤ (pr.slice[(z' : ℕ)]'hz'_pr).r := by
      rcases h_classify (z' : ℕ) hz'_pr h_pr_z_lt_k with ⟨m, hm_rk⟩ | hfresh
      · have h_z_psi_m : (z' : ℕ) = (hpsi nba c x hpos k hdom m).val := by
          by_contra hne_zm
          exact h_inj (z' : ℕ) _ hz'_pr (h_ψ_pr_lt m (by omega)) hne_zm
            (by rw [h_ψ_r_exact m (by omega), ← hm_rk])
        have h_psi_j_lt_psi_m : ((hpsi nba c x hpos k hdom j :
            Fin (hpsiComponent nba c x hpos).arity) : ℕ)
            < ((hpsi nba c x hpos k hdom m :
                Fin (hpsiComponent nba c x hpos).arity) : ℕ) := by
          have h1 := h_psi_lt_z
          rw [h_z_psi_m] at h1
          exact h1
        -- j < m (else the ψ order or the rank exactness breaks)
        have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
          by_contra hne_jm
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
          · have hlt1 := h_ψ_pos_lt m j (by omega) hjk hmlt
            rw [h_z_psi_m] at h_psi_lt_z
            omega
          · have hmj : m = j := Fin.ext hmeq
            subst hmj
            omega
        -- none-parent means no smaller rank to the right: contradiction
        have h_no_smaller := parent_none_no_smaller c hpar h_j_lt_m
        exact Nat.le_trans (Fin.le_def.mp h_no_smaller) (le_of_eq hm_rk.symm)
      · have hlt_pool : (c.rank j : ℕ) < poolSize := (c.rank j).isLt
        omega
    have hlt : (pr.slice[(z' : ℕ)]'hz'_pr).r
        < (pr.slice[(hpsi nba c x hpos k hdom j).val]'(h_ψ_pr_lt j hjk)).r :=
      (h_norm_lt_iff z' _).mpr h_rk_z_lt
    rw [h_ψ_r_exact j hjk] at hlt
    omega
  · -- Some case: c.parent j = some q
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    have hpar_eq : c.parent j = some q := hq.symm
    rw [hpar_eq, Option.map_some]
    have hj_lt_q : (j : ℕ) < q := parent_right_of c hpar_eq
    have hq_rk_lt : c.rank q < c.rank j := parent_rank_lt c hpar_eq
    have hq_lt_k : (c.rank q : ℕ) < k := by have := hjk; omega
    have h_psi_lt : ((hpsi nba c x hpos k hdom j : Fin (hpsiComponent nba c x hpos).arity) : ℕ)
        < ((hpsi nba c x hpos k hdom q : Fin (hpsiComponent nba c x hpos).arity) : ℕ) :=
      h_ψ_pos_lt j q hjk hq_lt_k hj_lt_q
    have h_rk_q_lt_j : ((hpsiComponent nba c x hpos).rank
        (hpsi nba c x hpos k hdom q) : ℕ)
        < ((hpsiComponent nba c x hpos).rank (hpsi nba c x hpos k hdom j) : ℕ) := by
      have hlt : (pr.slice[(hpsi nba c x hpos k hdom q).val]'(h_ψ_pr_lt q hq_lt_k)).r
          < (pr.slice[(hpsi nba c x hpos k hdom j).val]'(h_ψ_pr_lt j hjk)).r := by
        rw [h_ψ_r_exact q hq_lt_k, h_ψ_r_exact j hjk]
        exact Fin.lt_def.mpr hq_rk_lt
      exact (h_norm_lt_iff _ _).mp hlt
    -- minimality: every slot strictly between has component rank ≥ rank (hpsi j)
    have hmin : ∀ (k' : Fin (hpsiComponent nba c x hpos).arity),
        ((hpsi nba c x hpos k hdom j : Fin (hpsiComponent nba c x hpos).arity) : ℕ) < (k' : ℕ) →
        (k' : ℕ) < ((hpsi nba c x hpos k hdom q : Fin (hpsiComponent nba c x hpos).arity) : ℕ) →
        ((hpsiComponent nba c x hpos).rank (hpsi nba c x hpos k hdom j) : ℕ)
          ≤ ((hpsiComponent nba c x hpos).rank k' : ℕ) := by
      intro k' hkj' hkq'
      have hk'_pr : (k' : ℕ) < pr.slice.length := hns_eq ▸ k'.isLt
      by_cases hr_k' : (pr.slice[(k' : ℕ)]'hk'_pr).r < k
      · -- the low pruned rank at slot k' is ≥ c.rank j either way:
        -- old case: k' is the ψ-slot of an old m with j < m < q, and
        --   parent_interval gives c.rank j ≤ c.rank m = pr[k'].r;
        -- fresh case: pr[k'].r ≥ poolSize > c.rank j (Fin bound).
        have hle : (pr.slice[((hpsi nba c x hpos k hdom j :
            Fin (hpsiComponent nba c x hpos).arity) : ℕ)]'(
            h_ψ_pr_lt j hjk)).r ≤ (pr.slice[(k' : ℕ)]'hk'_pr).r := by
          rcases h_classify (k' : ℕ) hk'_pr hr_k' with ⟨m, hm_rk⟩ | hfresh
          · have h_k'_psi_m : (k' : ℕ) = (hpsi nba c x hpos k hdom m).val := by
              by_contra hne_km
              exact h_inj (k' : ℕ) _ hk'_pr (h_ψ_pr_lt m (by omega)) hne_km
                (by rw [h_ψ_r_exact m (by omega), ← hm_rk])
            have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
              by_contra hne_jm
              rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
              · have hlt1 := h_ψ_pos_lt m j (by omega) hjk hmlt
                rw [h_k'_psi_m] at hkj'
                omega
              · have hmj : m = j := Fin.ext hmeq
                subst hmj
                rw [h_k'_psi_m] at hkj'
                omega
            have h_m_lt_q : (m : ℕ) < q := by
              by_contra hne_mq
              rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_mq) with hqlt | hmeq
              · have hlt2 := h_ψ_pos_lt q m hq_lt_k (by omega) hqlt
                rw [h_k'_psi_m] at hkq'
                omega
              · have hqm : q = m := Fin.ext hmeq
                subst hqm
                rw [h_k'_psi_m] at hkq'
                omega
            -- parent_interval: rank j ≤ rank m = pr[k'].r
            have h_rk_j_le_m : c.rank j ≤ c.rank m :=
              parent_interval c hpar_eq (by omega) (by omega)
            rw [h_ψ_r_exact j hjk, hm_rk]
            exact Fin.le_def.mpr h_rk_j_le_m
          · have hlt_pool : (c.rank j : ℕ) < poolSize := (c.rank j).isLt
            rw [h_ψ_r_exact j hjk]
            omega
        exact (h_norm_le_iff _ k').mp hle
      · -- k' holds a ≥ k pruned rank, so its component rank is ≥ k > rank (hpsi j)... ≤:
        have hle : (pr.slice[((hpsi nba c x hpos k hdom j : Fin (hpsiComponent nba c x hpos).arity) : ℕ)]'(
            h_ψ_pr_lt j hjk)).r ≤ (pr.slice[(k' : ℕ)]'hk'_pr).r := by
          rw [h_ψ_r_exact j hjk]
          have : k ≤ (pr.slice[(k' : ℕ)]'hk'_pr).r := Nat.not_lt.mp hr_k'
          omega
        exact (h_norm_le_iff _ k').mp hle
    exact parent_eq_some _ h_psi_lt (Fin.lt_def.mpr h_rk_q_lt_j) hmin

private lemma walkUp_self_mem {poolSize : ℕ} (c : Component Q poolSize)
    (p : Fin c.arity) : ∀ fuel : ℕ, 0 < fuel → (c.rank p : ℕ) ∈ walkUp c fuel p := by
  intro fuel hfuel
  obtain ⟨n, hn⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  rw [hn, walkUp_succ]
  exact List.mem_cons_self

/-- The chain-transport engine for the regime kill (thesis det:1513-1522):
    at a position whose whole parent-chain has rank `< k`, the transition
    component's rank profile at the psi-image slot EQUALS the old profile:
    the head rank is preserved identically (normalize's density), and the
    parent maps to the psi-image of the old parent (`hpsi_parent`), so the
    chain reproduces value by value.  Fuel induction peels the chain one
    step at a time via `rankProfile_cons_parent`; the density hypothesis
    is stated at every position (`h_val`) so the induction can descend to
    the parents. -/
lemma hpsi_rankProfile_eq {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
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
    rankProfile (hpsiComponent nba c x hpos) (hpsi nba c x hpos k hdom j)
      = rankProfile c j := by
  -- the rank-preservation at an ARBITRARY position below k (the density
  -- equality); stated universally so the induction can use it at j'
  have hrk : ∀ l : Fin c.arity, (c.rank l : ℕ) < k →
      ((hpsiComponent nba c x hpos).rank (hpsi nba c x hpos k hdom l) : ℕ)
        = (c.rank l : ℕ) := by
    intro l hl
    have hplt : (hpsi nba c x hpos k hdom l).val <
        (prune (step nba c x)).slice.length :=
      hpsi_pr_lt nba c x hpos k hdom hl
    have hre : ((prune (step nba c x)).slice[(hpsi nba c x hpos k hdom l).val]'hplt).r
        = (c.rank l : ℕ) := hpsi_r_exact nba c x hpos k hdom hl
    have hlen := normalize_length (prune (step nba c x)).slice
    have hdense : ((normalize (prune (step nba c x)).slice)[
        (hpsi nba c x hpos k hdom l).val]'(by omega)).r
        = ((prune (step nba c x)).slice[(hpsi nba c x hpos k hdom l).val]'hplt).r := by
      apply normalize_dense_rank_eq_of_lt_k (prune (step nba c x)).slice h_inj
        (hpsi nba c x hpos k hdom l).val hplt
      intro v hv
      exact h_val l hl v (by omega)
    exact hdense.trans hre
  -- the induction on the chain: peel one parent step at a time
  have main : ∀ (fuel : ℕ) (j' : Fin c.arity), c.arity ≤ (j' : ℕ) + fuel →
      (c.rank j' : ℕ) < k →
      (∀ v ∈ walkUp c c.arity j', v < k) →
      rankProfile (hpsiComponent nba c x hpos)
        (hpsi nba c x hpos k hdom j') = rankProfile c j' := by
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
      · -- singleton: the psi-parent is none too, both profiles are [rank]
        have hpar_new := hpsi_parent nba c x hpos k hdom h_inj hjk'
        rw [hpar, Option.map_none] at hpar_new
        have h_old : rankProfile c j' = [(c.rank j' : ℕ)] := by
          show (walkUp c c.arity j').reverse = _
          have h1 : 0 < c.arity := c.arity_pos
          obtain ⟨n, hn⟩ : ∃ n, c.arity = n + 1 := ⟨c.arity - 1, by omega⟩
          rw [hn, walkUp_cons_none c n j' hpar]
          rfl
        have h_new : rankProfile (hpsiComponent nba c x hpos)
            (hpsi nba c x hpos k hdom j') =
            [((hpsiComponent nba c x hpos).rank (hpsi nba c x hpos k hdom j') : ℕ)] := by
          show (walkUp (hpsiComponent nba c x hpos)
            ((hpsiComponent nba c x hpos).arity)
            (hpsi nba c x hpos k hdom j')).reverse = _
          have h1 : 0 < (hpsiComponent nba c x hpos).arity :=
            (hpsiComponent nba c x hpos).arity_pos
          obtain ⟨n, hn⟩ : ∃ n, (hpsiComponent nba c x hpos).arity = n + 1 :=
            ⟨(hpsiComponent nba c x hpos).arity - 1, by omega⟩
          rw [hn, walkUp_cons_none (hpsiComponent nba c x hpos) n
            (hpsi nba c x hpos k hdom j') hpar_new]
          rfl
        rw [h_old, h_new, hrk j' hjk']
      · -- parent case: the chain of j' is rank j' :: (chain of p)
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists.mp hpar
        have hpar_eq : c.parent j' = some p := hp.symm
        have hpar_new := hpsi_parent nba c x hpos k hdom h_inj hjk'
        rw [hpar_eq] at hpar_new
        rw [Option.map_some] at hpar_new
        have hjp : (j' : ℕ) < (p : ℕ) := parent_right_of c hpar_eq
        have hjlt : (j' : ℕ) < c.arity := j'.isLt
        have hplt2 : (p : ℕ) < c.arity := p.isLt
        have hmem_p : (c.rank p : ℕ) ∈ walkUp c c.arity j' := by
          rw [show c.arity = (c.arity - 1) + 1 from by omega]
          rw [walkUp_succ, hpar_eq]
          simp only [if_pos hjp]
          exact List.mem_cons_of_mem _
            (walkUp_self_mem c p (c.arity - 1) (by omega))
        have hpk : (c.rank p : ℕ) < k := hch _ hmem_p
        have hchain_p : ∀ v ∈ walkUp c c.arity p, v < k := by
          intro v hv
          have hv_j : v ∈ walkUp c c.arity j' := by
            rw [show c.arity = (c.arity - 1) + 1 from by omega]
            rw [walkUp_succ, hpar_eq]
            simp only [if_pos hjp]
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
        have h_new : rankProfile (hpsiComponent nba c x hpos)
            (hpsi nba c x hpos k hdom j')
            = rankProfile (hpsiComponent nba c x hpos) (hpsi nba c x hpos k hdom p)
              ++ [((hpsiComponent nba c x hpos).rank (hpsi nba c x hpos k hdom j') : ℕ)] :=
          rankProfile_cons_parent (hpsiComponent nba c x hpos) hpar_new
        rw [h_old, h_new, ih_p, hrk j' hjk']
  have hj_le : c.arity ≤ (j : ℕ) + c.arity := by omega
  exact main c.arity j hj_le hjk hchain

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
  -- the merged ranks are pairwise distinct (the dense-rank bridge)
  have hpr_nodup : (((prune (step nba c x)).slice).map (·.r)).Nodup := by
    refine prune_ranks_nodup (step nba c x) ?_
    exact step_ranks_nodup_gen nba c x
  have hM_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup
    (stepMergeSpec nba c x σs hne) (ranks_injective_of_map_nodup hpr_nodup))
  -- the merged density below k: every pruned rank `< k` occurs in the
  -- merged map (the C1-singleton survival: the `< k` entry IS its group's
  -- merged entry)
  have hMval : ∀ (l : Fin c.arity), (c.rank l : ℕ) < k →
      ∀ v : ℕ, v < (c.rank l : ℕ) →
      v ∈ (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne)).map (·.r) := by
    intro l hl v hv
    obtain ⟨e₀, he₀_mem, he₀_r⟩ := List.mem_map.mp (h_val l hl v hv)
    obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp he₀_mem
    have hmr : ((prune (step nba c x)).slice[m]'hm).r = v := by
      rw [hmeq]; exact he₀_r
    have hvk : ((prune (step nba c x)).slice[m]'hm).r < k := by omega
    have hget := mergeSlice_get_of_lt_k (stepMergeSpec nba c x σs hne) hdom
      ⟨m, hm⟩ hvk
    have hbndm : (mergeSlotOf (stepMergeSpec nba c x σs hne) ⟨m, hm⟩ : ℕ)
        < (mergeSlice (prune (step nba c x)).slice
            (stepMergeSpec nba c x σs hne)).length :=
      (mergeSlotOf (stepMergeSpec nba c x σs hne) ⟨m, hm⟩).isLt
    have hget4m : ((mergeSlice (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne))[
          (mergeSlotOf (stepMergeSpec nba c x σs hne) ⟨m, hm⟩ : ℕ)]'hbndm).r
        = ((prune (step nba c x)).slice[m]'hm).r := congrArg PreEntry.r hget
    exact List.mem_map.mpr
      ⟨(mergeSlice (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne))[
          (mergeSlotOf (stepMergeSpec nba c x σs hne) ⟨m, hm⟩ : ℕ)]'hbndm,
      List.getElem_mem hbndm, by
        rw [hget4m, hmr]⟩
  -- the rank-preservation at an ARBITRARY position below k: the dense rank
  -- at the merged slot equals the survivor's raw rank (= the old rank)
  have hrk : ∀ l : Fin c.arity, (c.rank l : ℕ) < k →
      ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom l) : ℕ) = (c.rank l : ℕ) := by
    intro l hl
    have hs := rc_survives_position nba c x k l hdom hl
    -- hψσ l IS the merged slot of the survivor's group (definitional)
    have hbnd : (stepMergeSpec nba c x σs hne).grp
        ⟨hs.choose, hs.choose_spec.choose⟩
        < (normalize (mergeSlice (prune (step nba c x)).slice
            (stepMergeSpec nba c x σs hne))).length := by
      rw [normalize_length, mergeSlice_length]
      exact Nat.lt_succ_of_le
        ((stepMergeSpec nba c x σs hne).grp_le_grpMax
          ⟨hs.choose, hs.choose_spec.choose⟩)
    have hbnd2 : (stepMergeSpec nba c x σs hne).grp
        ⟨hs.choose, hs.choose_spec.choose⟩
        < (mergeSlice (prune (step nba c x)).slice
            (stepMergeSpec nba c x σs hne)).length := by
      have h := mergeSlice_length (stepMergeSpec nba c x σs hne)
      have h2 := (stepMergeSpec nba c x σs hne).grp_le_grpMax
        ⟨hs.choose, hs.choose_spec.choose⟩
      omega
    have hlit : hpsiσ nba c x σs hpos k hdom l
        = ⟨(stepMergeSpec nba c x σs hne).grp
            ⟨hs.choose, hs.choose_spec.choose⟩, hbnd⟩ := by
      unfold hpsiσ
      rw [dif_pos hl]
    have hrank_def : ((msComponentTransition nba c x σs hpos).rank
        (hpsiσ nba c x σs hpos k hdom l) : ℕ)
        = ((transSliceM nba c x σs hpos).get
          (hpsiσ nba c x σs hpos k hdom l)).r :=
      macroTransition_rank_eq_r nba ⟨poolSize, c⟩ x σs hpos _
    -- the merged raw rank at the slot = the survivor's raw = the old rank
    have hraw2 : ((mergeSlice (prune (step nba c x)).slice
          (stepMergeSpec nba c x σs hne))[
          (stepMergeSpec nba c x σs hne).grp
          ⟨hs.choose, hs.choose_spec.choose⟩]'hbnd2).r
        = (c.rank l : ℕ) := by
      have he3 : ((mergeSlice (prune (step nba c x)).slice
            (stepMergeSpec nba c x σs hne))[
            (stepMergeSpec nba c x σs hne).grp
            ⟨hs.choose, hs.choose_spec.choose⟩]'hbnd2).r
          = (mergedEntry (prune (step nba c x)).slice
            (stepMergeSpec nba c x σs hne)
            ⟨(stepMergeSpec nba c x σs hne).grp
            ⟨hs.choose, hs.choose_spec.choose⟩,
            mergeSlotOf_lt_grpMax (stepMergeSpec nba c x σs hne)
              ⟨hs.choose, hs.choose_spec.choose⟩⟩).r :=
        congrArg PreEntry.r (mergeSlice_getElem (stepMergeSpec nba c x σs hne)
          ⟨(stepMergeSpec nba c x σs hne).grp
          ⟨hs.choose, hs.choose_spec.choose⟩,
          mergeSlotOf_lt_grpMax (stepMergeSpec nba c x σs hne)
            ⟨hs.choose, hs.choose_spec.choose⟩⟩ hbnd2)
      have hget6 : ((prune (step nba c x)).slice[hs.choose]'
          hs.choose_spec.choose).r
          = (((prune (step nba c x)).slice).get
            ⟨hs.choose, hs.choose_spec.choose⟩).r := rfl
      have he4 : (mergedEntry (prune (step nba c x)).slice
            (stepMergeSpec nba c x σs hne)
            ⟨(stepMergeSpec nba c x σs hne).grp
            ⟨hs.choose, hs.choose_spec.choose⟩,
            mergeSlotOf_lt_grpMax (stepMergeSpec nba c x σs hne)
              ⟨hs.choose, hs.choose_spec.choose⟩⟩).r
          = ((prune (step nba c x)).slice[hs.choose]'
            hs.choose_spec.choose).r := by
        have hb : ((prune (step nba c x)).slice[
            (⟨hs.choose, hs.choose_spec.choose⟩ :
              Fin (List.length (prune (step nba c x)).slice))]).r
            = ((prune (step nba c x)).slice[hs.choose]'hs.choose_spec.choose).r := rfl
        have hme := mergedEntry_of_lt_k (stepMergeSpec nba c x σs hne) hdom
          ⟨hs.choose, hs.choose_spec.choose⟩
          (by
            rw [hb, hget6, rc_survivor_rank nba c x k hdom hl]
            exact hl)
        exact congrArg PreEntry.r hme
      rw [he3, he4]
      exact hget6.trans (rc_survivor_rank nba c x k hdom hl)
    -- the dense rank at the merged slot = the merged raw rank there
    have hdense : ((transSliceM nba c x σs hpos).get
        ⟨(stepMergeSpec nba c x σs hne).grp
          ⟨hs.choose, hs.choose_spec.choose⟩, hbnd⟩).r
        = ((mergeSlice (prune (step nba c x)).slice
            (stepMergeSpec nba c x σs hne))[
            (stepMergeSpec nba c x σs hne).grp
            ⟨hs.choose, hs.choose_spec.choose⟩]'hbnd2).r := by
      have hgetform : ((transSliceM nba c x σs hpos).get
          ⟨(stepMergeSpec nba c x σs hne).grp
            ⟨hs.choose, hs.choose_spec.choose⟩, hbnd⟩)
          = ((normalize (mergeSlice (prune (step nba c x)).slice
              (stepMergeSpec nba c x σs hne)))[
              (stepMergeSpec nba c x σs hne).grp
              ⟨hs.choose, hs.choose_spec.choose⟩]'hbnd) := rfl
      rw [hgetform]
      apply normalize_dense_rank_eq_of_lt_k (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne)) hM_inj
        ((stepMergeSpec nba c x σs hne).grp ⟨hs.choose, hs.choose_spec.choose⟩) hbnd2
      intro v hv
      have hv2 : v < (c.rank l : ℕ) := by omega
      exact hMval l hl v hv2
    rw [hrank_def, hlit]
    exact hdense.trans hraw2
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
          show (walkUp c c.arity j').reverse = _
          have h1 : 0 < c.arity := c.arity_pos
          obtain ⟨n, hn⟩ : ∃ n, c.arity = n + 1 := ⟨c.arity - 1, by omega⟩
          rw [hn, walkUp_cons_none c n j' hpar]
          rfl
        have h_new : rankProfile (msComponentTransition nba c x σs hpos)
            (hpsiσ nba c x σs hpos k hdom j') =
            [((msComponentTransition nba c x σs hpos).rank
              (hpsiσ nba c x σs hpos k hdom j') : ℕ)] := by
          show (walkUp (msComponentTransition nba c x σs hpos)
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
          simp only [if_pos hjp]
          exact List.mem_cons_of_mem _
            (walkUp_self_mem c p (c.arity - 1) (by omega))
        have hpk : (c.rank p : ℕ) < k := hch _ hmem_p
        have hchain_p : ∀ v ∈ walkUp c c.arity p, v < k := by
          intro v hv
          have hv_j : v ∈ walkUp c c.arity j' := by
            rw [show c.arity = (c.arity - 1) + 1 from by omega]
            rw [walkUp_succ, hpar_eq]
            simp only [if_pos hjp]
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
