import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.MacroState
import LeanNbadet.Determinize.Pipeline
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

/-- Tree-preserving `macroTransition` (R4): wraps `msComponentTransition`
    (normalize + preSliceToComponent_normalize), producing a `MacroStateAt`
    whose `comp.rank i = (ns.get i).r` (the slice's `.r` field, NOT `id`).
    The rank tree is preserved, so `rankProfile` is a multi-element rank-tree
    path. This is the transition the soundness refactor (R5) uses. -/
noncomputable def macroTransition (nba : NA.Buchi Q Symbol)
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length) :
    MacroStateAt Q :=
  ⟨(normalize (prune (step nba ms.comp x)).slice).length,
   msComponentTransition nba ms.comp x hpos⟩

/-- **Tree-model rank (R4 core):** for `c' = macroTransition ms x hpos`,
    `(c').comp.rank i = ((normalize (prune (step ms.comp x)).slice).get i).r` —
    the rank is the slice's `.r` field (the order-respecting dense bijection),
    NOT the flat model's `rank = id`. Since the slice's ranks are distinct and
    `< ps.length`, the rank tree (`parent i = nearest j > i with rank j < rank i`)
    is non-trivial and `rankProfile` is a multi-element path. Proven by `rfl`
    (`macroTransition` via `preSliceToComponent_normalize`). -/
lemma macroTransition_rank_eq_r (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length)
    (i : Fin (macroTransition nba ms x hpos).comp.arity) :
    ((macroTransition nba ms x hpos).comp.rank i : ℕ) =
      ((normalize (prune (step nba ms.comp x)).slice).get
        (i : Fin (normalize (prune (step nba ms.comp x)).slice).length)).r := by
  rfl


/-! ## The position map ψ (det:1482–1490) -/

/-- The transition component `c₁` obtained from `c` by consuming symbol `x`
    (the `ms.comp → ms₁.comp` step of the soundness argument). Its type
    mentions `hpos` in the pool size, following `macroTransition`. -/
noncomputable def hpsiComponent {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    Component Q (normalize (prune (step nba c x)).slice).length :=
  (msComponentTransition nba c x hpos)

/-! ## The position map ψ (det:1482–1490) -/

/-- **The position map ψ** (det:1482–1490). For a `< k` position `j`, ψ j is the
    canonical surviving slot of `rightChild c j x` in the pruned slice (the
    `Classical.choose` of the survival statement); for `≥ k` positions the
    fallback is slot 0 (never used by the ANC correspondence). Codomain:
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
    convert h1 using 1 <;> rfl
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
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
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
    convert h1 using 1 <;> rfl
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
    convert h1 using 1 <;> rfl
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


end LeanNbadet.Determinize.Soundness
