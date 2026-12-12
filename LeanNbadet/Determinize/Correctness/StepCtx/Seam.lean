/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import LeanNbadet.Determinize.Data.Component
public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.MergeTheory
public import LeanNbadet.Determinize.Normalize
public import LeanNbadet.Determinize.PruneFacts
public import LeanNbadet.Determinize.ComponentOf
public import LeanNbadet.Determinize.Correctness.ProfileTheory
public import LeanNbadet.Determinize.Correctness.RankTree
public import LeanNbadet.Determinize.Correctness.Hpsi

/-!
# The seam-context bundle (M4.4c B-phase)

The B/C seam blocks of `step_profile_mono` and their σ rework are proved
against a bundle of rank-bridge facts between two components: the survivor
floor, the dense-rank bound and the classify-default.  The identity side
instantiates the bundle inside `step_profile_mono`; the σ side (the δ-phase)
instantiates it at the mergedEntry level.

## Contents
- The B1 root and boundary cases (`profileLEk_root_of_rank_le`,
  `profileLEk_boundary_of_parent_lt_k`).
- The ω survivor-slot witness and the pruned rank anchor
  (`survivor_slot_witness_ω`, `prune_survivor_rank_at_count`).
- The regime-(i)/(ii) gap cases (`gek_regime_gap`, `gek_regime_all_ge`) and
  their dispatcher `gek_seam_profileLEk`.

Thesis: the soundness seam (det:1454–1536).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ### B1: the root case -/

/-- **The root-seam profileLEk (M4.4c B1).**  If `p` is a root of `c` with
    `k ≤ c.rank p`, and `u` is a
    survivor of `c` with `k ≤ c₁.rank u ≤ c.rank p`, then
    `profileLEk k (rp c₁ u) (rp c p)`.  The proof compares the k-cuts: the
    goal side is the singleton `[c.rank p]` (rank p ≥ k dropped); the source
    side is a nonempty strictly-increasing profile whose every element is at
    most its last element `c₁.rank u`. -/
lemma profileLEk_root_of_rank_le {poolSize poolSize₁ : ℕ}
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity)
    (hpar_p : c.parent p = none)
    (hge : k ≤ (c.rank p : ℕ))
    (hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ)) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  rw [rankProfile_root c hpar_p]
  -- Every element of rp c₁ u is at most its last element c₁.rank u.
  have h_elems : ∀ x ∈ rankProfile c₁ u, x ≤ (c₁.rank u : ℕ) := by
    have hpair := rankProfile_strictly_increasing c₁ u
    have hlast := rankProfile_last c₁ u
    intro x hx
    have hxl := pairwise_lt_le_getLast hpair x hx
    rw [hlast] at hxl
    simpa using hxl
  -- Decompose the profile into head + rest.
  have h_A_ne : rankProfile c₁ u ≠ [] := by
    have h1 := rankProfile_nonempty c₁ u
    intro h0
    rw [h0] at h1
    simp at h1
  obtain ⟨a_head, A_rest, hA_cons⟩ := List.exists_cons_of_ne_nil h_A_ne
  have h_head_le : a_head ≤ (c₁.rank u : ℕ) :=
    h_elems a_head (by rw [hA_cons]; simp)
  have h_head_le_p : a_head ≤ (c.rank p : ℕ) := h_head_le.trans hle₁
  rw [hA_cons]
  by_cases h_head_k : a_head < k
  · -- head < k ≤ rank p: the kcut's head is a_head, so the k-cuts compare
    -- by their first elements.
    have h_kc_head : (kcut k (a_head :: A_rest)).head? = some a_head := by
      rw [kcut_head (A := a_head :: A_rest) (by simp)]
      simp
    have h_kc_ne : (kcut k (a_head :: A_rest)) ≠ [] :=
      kcut_ne_nil_of_ne_nil (A := a_head :: A_rest) (by simp)
    obtain ⟨t, hkc_eq⟩ : ∃ t, kcut k (a_head :: A_rest) = a_head :: t := by
      cases hkc : kcut k (a_head :: A_rest) with
      | nil => exact absurd hkc h_kc_ne
      | cons h t' =>
        refine ⟨t', ?_⟩
        have h_h : h = a_head := by
          have : (h :: t').head? = some a_head := by
            rw [← hkc]; exact h_kc_head
          simpa only [List.head?_cons, Option.some.injEq] using this
        rw [h_h]
    change profileLT (kcut k (a_head :: A_rest)) (kcut k [↑(c.rank p)]) ∨
         kcut k (a_head :: A_rest) = kcut k [↑(c.rank p)]
    rw [kcut_singleton, hkc_eq]
    exact Or.inl (profileLT_cons_singleton t (by omega))
  · -- head ≥ k: the kcut is the singleton [a_head]; compare singletons.
    have h_kc : kcut k (a_head :: A_rest) = [a_head] := by
      unfold kcut
      have hd : decide (a_head < k) = false := by simp; omega
      simp only [List.takeWhile_cons,  List.dropWhile_cons, hd]
      simp
    change profileLT (kcut k (a_head :: A_rest)) (kcut k [↑(c.rank p)]) ∨
         kcut k (a_head :: A_rest) = kcut k [↑(c.rank p)]
    rw [h_kc, kcut_singleton]
    by_cases h_eq : a_head = (c.rank p : ℕ)
    · exact Or.inr (by rw [h_eq])
    · exact Or.inl (profileLT_cons_singleton [] (by omega))

/-- **The boundary-parent seam profileLEk (M4.4c B2, ω-form).**  Pure
    component-level profile comparison: if `p` has parent `parent_p` of rank
    `< k`, `k ≤ c₁.rank u ≤ c.rank p`, and the slot facts arrive as
    hypotheses — `u` sits strictly left of `ψ parent_p` with the window
    minimality `∀ k' ∈ (u, ψ parent_p), c₁.rank u ≤ c₁.rank k'` — then
    `profileLEk k (rp c₁ u) (rp c parent_p ++ [c.rank p])`.  The
    `c₁.parent u = some (ψ parent_p)` fact comes from the window minimality
    (`parent_eq_some`), so `rp c₁ u` extends `rp c₁ (ψ parent_p)` by the ≥k
    boundary rank; both chains are all-<k (the chain via
    `cross_component_profileLEk_chain`), so the k-cut comparison reduces to
    the chain's `profileLEk` with the ≥k boundary ranks appended.  The slot
    facts are derived identity-side by `boundary_facts_of_survivor_slot` and
    σ-side by the σ-glue, so this lemma serves both pipelines. -/
lemma profileLEk_boundary_of_parent_lt_k {poolSize poolSize₁ : ℕ}
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (k : ℕ)
    (p parent_p : Fin c.arity) (u : Fin c₁.arity)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hq_k : (c.rank parent_p : ℕ) < k)
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ))
    (hu_lt : u.val < (ψ parent_p).val)
    (hmin_window : ∀ k' : Fin c₁.arity, (u : ℕ) < (k':ℕ) → (k':ℕ) < (ψ parent_p).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ)) :
    profileLEk k (rankProfile c₁ u)
      (rankProfile c parent_p ++ [(c.rank p : ℕ)]) := by
  classical
  have h_elems_le := @rankProfile_elems_le Q
  -- (η) the boundary-parent fact
  have hpar_u : c₁.parent u = some (ψ parent_p) :=
    parent_eq_some c₁ hu_lt
      (by have := hψ_rank parent_p hq_k; omega)
      hmin_window
  -- (θ) the profile argument
  have h_chain_q : profileLEk k (rankProfile c₁ (ψ parent_p))
      (rankProfile c parent_p) :=
    cross_component_profileLEk_chain c c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays
      k parent_p hq_k
  have hψq_rank_le : (c₁.rank (ψ parent_p) : ℕ) ≤ (c.rank parent_p : ℕ) :=
    hψ_rank parent_p hq_k
  have hX_all_lt : ∀ x ∈ rankProfile c₁ (ψ parent_p), x < k := by
    intro x hx
    have h1 := h_elems_le c₁ (ψ parent_p) x hx
    omega
  have hY_all_lt : ∀ x ∈ rankProfile c parent_p, x < k := by
    intro x hx
    have h1 := h_elems_le c parent_p x hx
    omega
  have hkcX : kcut k (rankProfile c₁ (ψ parent_p))
      = rankProfile c₁ (ψ parent_p) := kcut_of_all_lt hX_all_lt
  have hkcY : kcut k (rankProfile c parent_p)
      = rankProfile c parent_p := kcut_of_all_lt hY_all_lt
  have hkc_chain : profileLT (rankProfile c₁ (ψ parent_p))
      (rankProfile c parent_p) ∨
      rankProfile c₁ (ψ parent_p) = rankProfile c parent_p := by
    have h2' := h_chain_q
    simp only [profileLEk, hkcX, hkcY] at h2'
    exact h2'
  simp only [profileLEk]
  rw [rankProfile_cons_parent c₁ hpar_u,
    kcut_append_boundary hX_all_lt hge₁,
    kcut_append_boundary hY_all_lt hge]
  exact profileLT_append_boundaries hX_all_lt hY_all_lt hge₁ hge
    hkc_chain hle₁



/-- **The witness-slot extractor, ω-form (M4.4c, the slot-map instantiation of
    `survivor_slot_witness`).**  A surviving pr-entry carrying the set of a
    nonempty step entry at index `i` yields a slot `z` with `u ≤ z`, `z` at
    the slot-map image `ω σ(i)` of the entry's survivor position, and
    `c₁.rank z ≤ e'.r`.  The rank step goes through the display slice `D`
    (identity: the dense-normalized pruned slice; merge: the merged slice),
    supplied as the `hrk`/`hD_le` bridge pair, so the lemma serves both
    pipelines. -/
lemma survivor_slot_witness_ω {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (u : Fin c₁.arity) (i : ℕ)
    (ωs : SlotMap (prune (step nba c x)).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune (step nba c x)).slice.length → ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune (step nba c x)).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r)
    (hi : i < (step nba c x).length)
    (hne_i : ((step nba c x)[i]'hi).s.Nonempty)
    (hu_le : u.val ≤ ωs.ω (((step nba c x).take i).filter (·.s.Nonempty)).length)
    (e' : PreEntry Q)
    (he'mem : e' ∈ (prune (step nba c x)).slice)
    (he's : e'.s = ((step nba c x)[i]'hi).s) :
    ∃ z : Fin c₁.arity, u.val ≤ z.val ∧
      z.val = ωs.ω (((step nba c x).take i).filter (·.s.Nonempty)).length ∧
      (c₁.rank z : ℕ) ≤ e'.r := by
  let ps := step nba c x
  let pr := prune ps
  obtain ⟨a, ha, ha_s, ha_count⟩ := prune_slice_getElem_of_nonempty ps i hi hne_i
  obtain ⟨m, hm, hme'⟩ := List.mem_iff_getElem.mp he'mem
  have hsame : ((prune ps).slice[m]'hm).s = ((prune ps).slice[a]'ha).s := by
    rw [hme', he's, ha_s]
  have hma : m = a := prune_slice_set_injective ps
    (step_pairwise_disjoint nba c x) m a hm ha hsame
  subst hma
  have hz_len : ωs.ω m < c₁.arity := hω_lt m ha
  refine ⟨⟨ωs.ω m, hz_len⟩, ?_, ?_, ?_⟩
  · change u.val ≤ ωs.ω m
    rw [ha_count]
    exact hu_le
  · exact congrArg ωs.ω ha_count
  · have hzr : (c₁.rank (⟨ωs.ω m, hz_len⟩ : Fin c₁.arity) : ℕ)
        = (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hz_len)⟩).r := hrk _
    have hD := hD_le m ha
    have hme'2 : ((prune ps).slice[m]'ha) = e' := hme'
    calc (c₁.rank (⟨ωs.ω m, hz_len⟩ : Fin c₁.arity) : ℕ)
        = (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hz_len)⟩).r := hzr
      _ ≤ ((prune ps).slice[m]'ha).r := hD
      _ = e'.r := by rw [hme'2]

/-- **The survivor's exact rank at its σ-position (M4.4c, geometric).**  For
    a component index `j` with rank `< k ≤ domRank`, the pruned entry at the
    survivor position `σ(2j + 1) = #(nonempty in take (2j + 1))` carries exactly
    the rank `c.rank j` (ranks below `domRank` are never consolidated).  This
    is the anchor fact for the slot map's right-anchored strictness: the
    `< k` entry sits at a known pruned position. -/
lemma prune_survivor_rank_at_count {poolSize : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) (k : ℕ)
    (j : Fin c.arity)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (hjk : (c.rank j : ℕ) < k)
    (hj21 : 2 * (j : ℕ) + 1 < (step nba c x).length) :
    ∃ (hm : (((step nba c x).take (2 * (j : ℕ) + 1)).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take (2 * (j : ℕ) + 1)).filter (·.s.Nonempty)).length, hm⟩).r
        = (c.rank j : ℕ) := by
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k j hdom hjk
  have hrc_s : ((step nba c x)[2 * (j : ℕ) + 1]'hj21).s = rightChild nba c j x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x j hj21)
  have hne : ((step nba c x)[2 * (j : ℕ) + 1]'hj21).s.Nonempty := by
    rw [hrc_s, ← hs]
    exact prune_keeps_nonempty (step nba c x) _ (List.get_mem _ _)
  have hpos : idx = (((step nba c x).take (2 * (j : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count (step nba c x)
      (step_pairwise_disjoint nba c x) (2 * (j : ℕ) + 1) hj21 hne idx hidx
      (hs.trans hrc_s.symm)
  refine ⟨hpos ▸ hidx, ?_⟩
  have hFin : (⟨(((step nba c x).take (2 * (j : ℕ) + 1)).filter (·.s.Nonempty)).length,
      hpos ▸ hidx⟩ : Fin (prune (step nba c x)).slice.length)
      = ⟨idx, hidx⟩ := Fin.ext hpos.symm
  rw [hFin]
  exact hr

/-- **The regime-(i) seam profileLEk (M4.4c B3b, ω-form).**  `parent_p`'s
    chain descends to a first `< k` node `t₀` (with the boundary child
    `child`): the old k-cut decomposes as `rp c t₀ ++ [rank child]`, the new
    one as `rp c₁ (ψ t₀) ++ [b]`; the `< k` prefixes correspond
    (cross-component chain at `t₀`), and the boundary crux `b ≤ rank child`
    comes from the RC(child)-slot witness (its own survivor, or the nearest
    absorber to its left).  Fully hypothesis-based over the slot-map bundle:
    the slot identifications arrive as `hslot_ω`/`hψ_img`, the `< k` slot
    exclusion as the pipeline prelude `hpre_lt_k` (identity: the ns-bridge;
    σ: the C1 singleton), the window steps are derived from the slot map's
    right-anchored strictness at the `< k` survivor anchor
    (`prune_survivor_rank_at_count`), and the witness rank steps through the
    display-slice bridge pair.  The classify/pinning core is shared. -/
lemma gek_regime_gap {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (parent_p : Fin c.arity) (t₀ child : Fin c.arity)
    (u : Fin c₁.arity) (J : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (ωs : SlotMap (prune (step nba c x)).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune (step nba c x)).slice.length → ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune (step nba c x)).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hpar_p : c.parent p = some parent_p)
    (hq_ge : k ≤ (c.rank parent_p : ℕ))
    (ht₀_ge : (parent_p : ℕ) ≤ (t₀ : ℕ))
    (ht₀_k : (c.rank t₀ : ℕ) < k)
    (hexcl_t₀ : ∀ m : Fin c.arity, (parent_p : ℕ) < (m : ℕ) → (m : ℕ) < (t₀ : ℕ) →
      k ≤ (c.rank m : ℕ))
    (hchild_ge : (parent_p : ℕ) ≤ (child : ℕ))
    (hchild_lt : (child : ℕ) < (t₀ : ℕ))
    (hchild_par : c.parent child = some t₀)
    (hchild_k : k ≤ (c.rank child : ℕ))
    (hchild_chain : ∃ rest : List ℕ,
      rankProfile c parent_p = rankProfile c child ++ rest)
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune (step nba c x)).slice.length),
        ωs.ω l = (j' : ℕ) ∧
        ((prune (step nba c x)).slice.get ⟨l, hl⟩).r < k)
    (hslot_ω : u.val = ωs.ω (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = ωs.ω (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (rankProfile c₁ u)
      (rankProfile c parent_p ++ [(c.rank p : ℕ)]) := by
  let ps := step nba c x
  let pr := prune ps
  have h_elems_le := @rankProfile_elems_le Q
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    fun j₁ j₂ hle _ => filter_nonempty_position_mono ps j₁ j₂ hle
  -- (α) the RC(t₀) survivor anchor: the pruned entry at σ(2t₀ + 1) has rank t₀
  have hq21 : 2 * (t₀ : ℕ) + 1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hψt0_sigma : (ψ t₀).val =
      ωs.ω ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    hψ_img t₀ ht₀_k
  obtain ⟨hct₀, ht₀rank⟩ :=
    prune_survivor_rank_at_count nba c x k t₀ hdom ht₀_k hq21
  -- (γ) position order: u < ψ t₀ (right-anchored strictness at the anchor)
  have h_p_lt_t0 : (p : ℕ) < (t₀ : ℕ) :=
    Nat.lt_of_lt_of_le (parent_right_of c hpar_p) ht₀_ge
  obtain ⟨haJ, haJ_len, -, haJ_count⟩ :=
    prune_slice_getElem_of_nonempty ps J hJ hJne
  have huJ_len : ((ps.take J).filter (·.s.Nonempty)).length
      < (prune ps).slice.length := haJ_count ▸ haJ_len
  have hu_lt_ψt0 : u.val < (ψ t₀).val := by
    rw [hslot_ω, hψt0_sigma]
    exact ωs.noskip_at ⟨_, huJ_len⟩ ⟨_, hct₀⟩
      (filter_nonempty_position_lt ps J (2 * (t₀ : ℕ) + 1) hJ hq21 (by omega) hJne)
      (lt_of_eq_of_lt ht₀rank ht₀_k)
  have hu_lt_ψt0' : (u : ℕ) < (ψ t₀ : ℕ) := hu_lt_ψt0
  -- (δ)+(ζ) c₁-side exclusion: every slot in (u, ψ t₀) has rank ≥ k —
  -- via the pipeline prelude (a <k slot has a <k pruned position in the
  -- slot map's image) and the shared classify/pinning core
  have hexcl_c1 : ∀ j' : Fin c₁.arity, (u : ℕ) < (j':ℕ) →
      (j':ℕ) < (ψ t₀ : ℕ) → k ≤ (c₁.rank j' : ℕ) := by
    intro j' huj' hj't₀
    by_contra hlt_k
    obtain ⟨l, hl_len, hl_img, hl_r⟩ := hpre_lt_k j' (by omega)
    -- place l in the pruned window [σ(J), σ(2t₀ + 1))
    have hJl : ((ps.take J).filter (·.s.Nonempty)).length ≤ l := by
      by_contra hgt
      have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
        (Nat.le_of_lt (by omega))
      rw [hl_img, ← hslot_ω] at h1
      omega
    have hlt₀ : l < ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length := by
      by_contra hge'
      have h1 := ωs.mono ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length l
        (Nat.le_of_not_lt hge')
      rw [← hψt0_sigma, hl_img] at h1
      omega
    -- classify l: its pruned rank < k is some component m's rank, or fresh
    rcases hclassify l hl_len hl_r with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : (c.rank m : ℕ) < k := by rw [← hm_rk]; exact hl_r
      -- the survivor of RC(m) sits at σ(2m + 1) with exactly rank m
      have hm21 : 2 * (m : ℕ) + 1 < (step nba c x).length := by
        rw [step_length nba c x]; omega
      obtain ⟨hmm, hmrank⟩ :=
        prune_survivor_rank_at_count nba c x k m hdom hm_lt_k hm21
      have hlm : l = ((ps.take (2 * (m : ℕ) + 1)).filter (·.s.Nonempty)).length := by
        by_contra hne
        exact h_inj l ((ps.take (2 * (m : ℕ) + 1)).filter (·.s.Nonempty)).length
          hl_len hmm hne (by rw [hm_rk]; exact hmrank.symm)
      -- the ψ-order pinnings
      have hψm_img := hψ_img m hm_lt_k
      have hu_lt_ψm : u.val < (ψ m).val := by
        rw [hψm_img, ← hlm, hl_img]; exact huj'
      have hψm_lt_ψt0 : (ψ m : ℕ) < (ψ t₀ : ℕ) := by
        rw [hψm_img, ← hlm, hl_img]; exact hj't₀
      -- m < t₀: else σ(2t₀ + 1) ≤ l and monotonicity flips the order
      have h_m_lt_t0 : (m : ℕ) < (t₀ : ℕ) := by
        by_contra hge2
        have h1 := ωs.mono ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length l
          (by rw [hlm]; exact hcount_mono (2 * (t₀ : ℕ) + 1) (2 * (m : ℕ) + 1) (by omega) hm21)
        rw [← hψt0_sigma, hl_img] at h1
        omega
      -- m > p: else l ≤ σ(J) and monotonicity flips the order
      have h_m_gt_p : (p : ℕ) < (m : ℕ) := by
        by_contra hle
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · exfalso
          have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
            (by rw [hlm]; exact hcount_mono (2 * (m : ℕ) + 1) J (by omega) hJ)
          rw [hl_img, ← hslot_ω] at h1
          omega
        · exfalso
          have hmp : m = p := Fin.eq_of_val_eq heq
          rw [hmp] at hm_lt_k
          omega
      -- m ∈ (p, t₀): excluded (m = parent_p, parent_interval, hexcl_t₀)
      by_cases hmp2 : (m : ℕ) = (parent_p : ℕ)
      · have hme : m = parent_p := Fin.eq_of_val_eq hmp2
        rw [hme] at hm_lt_k
        have hq := hq_ge
        omega
      rcases Nat.lt_or_ge (m : ℕ) (parent_p : ℕ) with hmlt | hmge
      · have hrk_p_le_m := parent_interval c hpar_p
          (k := m) (by omega) (by omega)
        omega
      · have hexcl' := hexcl_t₀ m (by omega) (by omega)
        omega
    · -- fresh: the slot's pruned rank ≥ poolSize > rank p ≥ k — contra
      have hfresh' : poolSize ≤ ((prune (step nba c x)).slice.get ⟨l, hl_len⟩).r :=
        hfresh
      have h1 : (c.rank p : ℕ) < poolSize := Fin.isLt _
      omega
  -- (η) old side: parent_p's chain down to t₀; child lies on the chain
  obtain ⟨tail₀, hsplit₀, htail₀_k⟩ :=
    chain_split_of_bounded_candidate c k parent_p t₀ hq_ge ht₀_k ht₀_ge
      hexcl_t₀
  obtain ⟨rest₀, hchain_child⟩ := hchild_chain
  have hrp_child : rankProfile c child
      = rankProfile c t₀ ++ [(c.rank child : ℕ)] :=
    rankProfile_cons_parent c hchild_par
  have hA0_lt : ∀ x ∈ rankProfile c t₀, x < k := by
    intro x hx
    have h1 := h_elems_le c t₀ x hx
    omega
  have hcut_old : kcut k (rankProfile c parent_p ++ [(c.rank p : ℕ)])
      = rankProfile c t₀ ++ [(c.rank child : ℕ)] := by
    have h1 : rankProfile c parent_p ++ [(c.rank p : ℕ)]
        = rankProfile c t₀ ++
            ((c.rank child : ℕ) :: (rest₀ ++ [(c.rank p : ℕ)])) := by
      rw [hchain_child, hrp_child]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [h1]
    exact kcut_append_ge_cons (rest₀ ++ [(c.rank p : ℕ)]) hA0_lt hchild_k
  -- (θ) new side: chain split of rp c₁ u at ψ t₀ (with the head bound)
  have hc1_t0_lt : (c₁.rank (ψ t₀) : ℕ) < k := by
    have h1 := hψ_rank t₀ ht₀_k
    omega
  obtain ⟨b, tailN, hsplitN, hb_k, htailN_k, hhead_bound⟩ :=
    chain_split_head_le c₁ k u (ψ t₀) hge₁ hc1_t0_lt hu_lt_ψt0'
      hexcl_c1
  have hA1_lt : ∀ x ∈ rankProfile c₁ (ψ t₀), x < k := by
    intro x hx
    have h1 := h_elems_le c₁ (ψ t₀) x hx
    omega
  have hcut_new : kcut k (rankProfile c₁ u)
      = rankProfile c₁ (ψ t₀) ++ [b] := by
    rw [hsplitN]
    exact kcut_append_ge_cons tailN hA1_lt hb_k
  -- (ι) the <k prefixes correspond (cross-component chain at t₀)
  have h_chain_t0 : profileLEk k (rankProfile c₁ (ψ t₀))
      (rankProfile c t₀) :=
    cross_component_profileLEk_chain c c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays
      k t₀ ht₀_k
  have hkcX : kcut k (rankProfile c₁ (ψ t₀))
      = rankProfile c₁ (ψ t₀) := kcut_of_all_lt hA1_lt
  have hkcY : kcut k (rankProfile c t₀) = rankProfile c t₀ :=
    kcut_of_all_lt hA0_lt
  have hkc_chain : profileLT (rankProfile c₁ (ψ t₀))
      (rankProfile c t₀) ∨
      rankProfile c₁ (ψ t₀) = rankProfile c t₀ := by
    have h2' := h_chain_t0
    simp only [profileLEk, hkcX, hkcY] at h2'
    exact h2'
  -- (κ) the boundary crux: b ≤ rank child, via the survivor slot of
  -- the RC(child) step entry (its own survivor if nonempty, else the
  -- nearest absorber to its left, per prune_absorb_empty_rank_le)
  have hp_lt_pp : (p : ℕ) < (parent_p : ℕ) := parent_right_of c hpar_p
  have hp_lt_child : (p : ℕ) < (child : ℕ) := by omega
  have hc21 : 2 * (child : ℕ) + 1 < ps.length := by
    rw [step_length nba c x]; omega
  have hrc_child_s : (ps[2 * (child : ℕ) + 1]'hc21).s
      = rightChild nba c child x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x child hc21)
  have hrj_child : (ps[2 * (child : ℕ) + 1]'hc21).r = (c.rank child : ℕ) :=
    congrArg PreEntry.r (step_entry_rightChild nba c x child hc21)
  have hmem_child : (ps[2 * (child : ℕ) + 1]'hc21) ∈ ps := List.getElem_mem hc21
  have hcrux : b ≤ (c.rank child : ℕ) := by
    by_cases hne_rcc : (ps[2 * (child : ℕ) + 1]'hc21).s.Nonempty
    · -- RC(child) survives on its own
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          (ps[2 * (child : ℕ) + 1]'hc21) hmem_child hne_rcc
      have hσlt : ωs.ω ((ps.take (2 * (child : ℕ) + 1)).filter (·.s.Nonempty)).length
          < (ψ t₀ : ℕ) := by
        rw [hψt0_sigma]
        obtain ⟨ha, haa, -, hacnt⟩ :=
          prune_slice_getElem_of_nonempty ps (2 * (child : ℕ) + 1) hc21 hne_rcc
        have hcc : ((ps.take (2 * (child : ℕ) + 1)).filter (·.s.Nonempty)).length
            < (prune ps).slice.length := hacnt ▸ haa
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩
          (filter_nonempty_position_lt ps (2 * (child : ℕ) + 1) (2 * (t₀ : ℕ) + 1)
            hc21 hq21 (by omega) hne_rcc)
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ω nba c c₁ x k
        u (2 * (child : ℕ) + 1) ωs hω_lt D hD_len hrk hD_le
        hc21 hne_rcc
        (by rw [hslot_ω]
            exact ωs.mono _ _
              (hcount_mono J (2 * (child : ℕ) + 1) (by omega) hc21))
        e' he'mem he's
      have hzlt : (z : ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσlt
      rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
      · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
        omega
      · -- z = u: b ≤ c₁.rank u = c₁.rank z ≤ e'.r ≤ rank child
        have hzeq' : z = u := Fin.ext hzeq.symm
        rw [hzeq'] at hzle
        have hb_u : b ≤ (c₁.rank u : ℕ) := by
          have h1 := h_elems_le c₁ u b (by rw [hsplitN]; simp)
          exact h1
        omega
    · -- RC(child) is empty: the nearest survivor absorbs it
      -- (packaged `last_nonempty_before` idiom)
      obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (2 * (child : ℕ) + 1)
          (by omega) hc21 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (2 * (child : ℕ) + 1)
          (ps[iM]'hiM_len : PreEntry Q)
          (ps[2 * (child : ℕ) + 1]'hc21)
          (List.getElem?_eq_getElem hiM_len)
          (List.getElem?_eq_getElem hc21)
          (by omega)
          hwin_empty
          hxs_get hne_rcc
      -- σ(iM) bounds: u.val ≤ σ(iM) < ψ t₀ (strict step at iM)
      have hσltM : ωs.ω ((ps.take iM).filter (·.s.Nonempty)).length
          < (ψ t₀ : ℕ) := by
        rw [hψt0_sigma]
        obtain ⟨ha, haa, -, hacnt⟩ :=
          prune_slice_getElem_of_nonempty ps iM hiM_len hxs_get
        have hcc : ((ps.take iM).filter (·.s.Nonempty)).length
            < (prune ps).slice.length := hacnt ▸ haa
        have hstep : ((ps.take iM).filter (·.s.Nonempty)).length
            < ((ps.take (iM + 1)).filter (·.s.Nonempty)).length :=
          filter_nonempty_position_lt ps iM (iM + 1) hiM_len
            (by omega) (by omega) hxs_get
        have hmono2 := hcount_mono (iM + 1) (2 * (t₀ : ℕ) + 1) (by omega) hq21
        have hbcM : ((ps.take iM).filter (·.s.Nonempty)).length
            < ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length := by omega
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩ hbcM
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ω nba c c₁ x k
        u iM ωs hω_lt D hD_len hrk hD_le
        hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hzlt : (z : ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσltM
      rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
      · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
        omega
      · have hzeq' : z = u := Fin.ext hzeq.symm
        rw [hzeq'] at hzle
        have hb_u : b ≤ (c₁.rank u : ℕ) := by
          have h1 := h_elems_le c₁ u b (by rw [hsplitN]; simp)
          exact h1
        omega
  -- (λ) finish: compare the decomposed k-cuts
  simp only [profileLEk]
  rw [hcut_new, hcut_old]
  exact profileLT_append_boundaries hA1_lt hA0_lt hb_k hchild_k hkc_chain
    hcrux


/-- **The regime-(ii) seam profileLEk (M4.4c B3c).**  `parent_p`'s chain is
    all ≥ k, so the old
    k-cut is the singleton `[r₀]` (the chain head); the new k-cut keeps `h₁`
    (the head of `rp c₁ u`) followed by its ≥k tail.  The head comparison
    `h₁ ≤ r₀` comes from the RC(j₀)-slot witness (the old head position's
    survivor, or the nearest absorber to its left). -/
lemma gek_regime_all_ge {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (parent_p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
    (ωs : SlotMap (prune (step nba c x)).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune (step nba c x)).slice.length → ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune (step nba c x)).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r)
    (hpar_p : c.parent p = some parent_p)
    (hall_ge : ∀ x ∈ rankProfile c parent_p, k ≤ x)
    (hge : k ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = ωs.ω (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (rankProfile c₁ u)
      (rankProfile c parent_p ++ [(c.rank p : ℕ)]) := by
  let ps := step nba c x
  have hdisj_ps := step_pairwise_disjoint nba c x
  have hp_lt_q : (p : ℕ) < (parent_p : ℕ) := parent_right_of c hpar_p
  obtain ⟨r₀, tR, j₀, hrp_old, hj₀_ge, hr₀_eq, hbound_old⟩ :=
    rankProfile_head_le c parent_p
  obtain ⟨h₁, tN, j₁N, hrp_new, hj₁N, hj₁N_eq, hbound_new⟩ :=
    rankProfile_head_le c₁ u
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < (step nba c x).length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    fun j₁ j₂ hle _ => filter_nonempty_position_mono (step nba c x) j₁ j₂ hle
  have hj021 : 2 * (j₀ : ℕ) + 1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hrc_j0 : ((step nba c x)[2 * (j₀ : ℕ) + 1]'hj021)
      = ⟨rightChild nba c j₀ x, (c.rank j₀ : ℕ)⟩ :=
    step_entry_rightChild nba c x j₀ hj021
  have h₁_le : h₁ ≤ r₀ := by
    by_cases hne_j0 : ((step nba c x)[2 * (j₀ : ℕ) + 1]'hj021).s.Nonempty
    · have hmem_j0 : ((step nba c x)[2 * (j₀ : ℕ) + 1]'hj021) ∈ ps := by
        rw [hrc_j0]; exact rightChild_rank_is_original nba c j₀ x
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          ((step nba c x)[2 * (j₀ : ℕ) + 1]'hj021) hmem_j0 hne_j0
      -- restate he's in the ps-entry form via hrc_j0
      have he's' : e'.s = (ps[2 * (j₀ : ℕ) + 1]'hj021).s := by
        rw [he's, hrc_j0]
      obtain ⟨z, hzu, -, hzle⟩ := survivor_slot_witness_ω nba c c₁ x k
        u (2 * (j₀ : ℕ) + 1) ωs hω_lt D hD_len hrk hD_le
        hj021 hne_j0
        (by rw [hslot_ω]
            exact ωs.mono _ _
              (hcount_mono J (2 * (j₀ : ℕ) + 1) (by omega) hj021))
        e' he'mem he's'
      have hb := hbound_new z hzu
      have hrj0 : ((step nba c x)[2 * (j₀ : ℕ) + 1]'hj021).r
          = (c.rank j₀ : ℕ) := by rw [hrc_j0]
      omega
    · -- RC(j₀) empty: the nearest survivor absorbs it
      -- (packaged `last_nonempty_before` idiom)
      obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (2 * (j₀ : ℕ) + 1)
          (by omega) hj021 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (2 * (j₀ : ℕ) + 1)
          (ps[iM]'hiM_len : PreEntry Q)
          ((step nba c x)[2 * (j₀ : ℕ) + 1]'hj021)
          (List.getElem?_eq_getElem hiM_len)
          (List.getElem?_eq_getElem hj021)
          (by omega)
          hwin_empty
          hxs_get hne_j0
      obtain ⟨z, hzu, -, hzle⟩ := survivor_slot_witness_ω nba c c₁ x k
        u iM ωs hω_lt D hD_len hrk hD_le
        hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hb := hbound_new z hzu
      have hrj0 : ((step nba c x)[2 * (j₀ : ℕ) + 1]'hj021).r
          = (c.rank j₀ : ℕ) := by rw [hrc_j0]
      omega
  have hall_p : ∀ x ∈ (rankProfile c parent_p ++ [(c.rank p : ℕ)]), k ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hall_ge x hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact hge
  have hL_old : (rankProfile c parent_p ++ [(c.rank p : ℕ)])
      = r₀ :: (tR ++ [(c.rank p : ℕ)]) := by rw [hrp_old, List.cons_append]
  have hcut_old : kcut k (rankProfile c parent_p ++ [(c.rank p : ℕ)]) = [r₀] := by
    rw [hL_old]
    exact kcut_cons_ge _ (hall_p r₀ (by rw [hL_old]; exact List.mem_cons_self))
  obtain ⟨t₁, hcut_new⟩ := kcut_cons_head (k := k) (h := h₁) tN
  simp only [profileLEk]
  rcases Nat.lt_or_eq_of_le h₁_le with hlt | heq
  · refine Or.inl ?_
    rw [hrp_new, hcut_new, hcut_old]
    exact profileLT_cons_singleton t₁ hlt
  · refine Or.inr ?_
    rw [hcut_old, hrp_new]
    rw [kcut_cons_ge tN (by
      have hk0 : k ≤ r₀ := hall_p r₀ (by rw [hL_old]; exact List.mem_cons_self)
      omega)]
    rw [heq]
/-- **The ≥k seam master (M4.4c B4, ω-form).**  If `u` is a surviving slot
    whose step-entry sits at step-index `J ∈ [2p, 2p+1]` (nonempty), with the
    survivor floor `k ≤ c₁.rank u ≤ c.rank p`, then
    `profileLEk k (rp c₁ u) (rp c p)`.  Fully hypothesis-based over the
    slot-map bundle (ωs, the display-slice bridge pair, `hslot_ω`, `hψ_img`),
    the `< k` prelude `hpre_lt_k`, and the per-parent boundary facts
    `hu_lt_ψ`/`hmin_window` — the identity pipeline instantiates them via
    `gek_seam_profileLEk_id`, the σ pipeline via its own glue.  Dispatch:
    `p` a root → B1 (`profileLEk_root_of_rank_le`); `p` with a parent of
    rank < k → B2 (`profileLEk_boundary_of_parent_lt_k`); a parent of
    rank ≥ k → `chain_descent_lt_split` into regime (i) (B3b
    `gek_regime_gap`) or regime (ii) (B3c `gek_regime_all_ge`). -/
lemma gek_seam_profileLEk {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (ωs : SlotMap (prune (step nba c x)).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune (step nba c x)).slice.length → ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune (step nba c x)).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ))
    (hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune (step nba c x)).slice.length),
        ωs.ω l = (j' : ℕ) ∧
        ((prune (step nba c x)).slice.get ⟨l, hl⟩).r < k)
    (hslot_ω : u.val = ωs.ω (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = ωs.ω (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length)
    (hu_lt_ψ : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      u.val < (ψ q).val)
    (hmin_window : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      ∀ k' : Fin c₁.arity, (u : ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ))
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  by_cases hpar_p : c.parent p = none
  · exact profileLEk_root_of_rank_le c c₁ k p u hpar_p hge hle₁
  · obtain ⟨parent_p, hpar_eq⟩ := Option.ne_none_iff_exists.mp hpar_p
    have hpar_p : c.parent p = some parent_p := hpar_eq.symm
    rw [rankProfile_cons_parent c hpar_p]
    by_cases hq_k : (c.rank parent_p : ℕ) < k
    · exact profileLEk_boundary_of_parent_lt_k c c₁ k p parent_p u ψ
        hψ_rank hψ_parent h_parent_stays hq_k hge hge₁ hle₁
        (hu_lt_ψ parent_p hpar_p hq_k) (hmin_window parent_p hpar_p hq_k)
    · have hq_ge : k ≤ (c.rank parent_p : ℕ) := by omega
      rcases chain_descent_lt_split c k parent_p hq_ge with
          ⟨t₀, child, ht₀_ge, ht₀_k, hexcl_t₀, hchild_ge, hchild_lt, hchild_par,
            hchild_k, hchild_chain⟩ | hall_ge
      · exact gek_regime_gap nba c c₁ x k p parent_p t₀ child u J
          hdom h_inj ωs hω_lt D hD_len hrk hD_le
          ψ hψ_rank hψ_parent h_parent_stays hclassify
          hpar_p hq_ge ht₀_ge ht₀_k hexcl_t₀
          hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge hge₁ hpre_lt_k hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact gek_regime_all_ge nba c c₁ x k p parent_p u J
          ωs hω_lt D hD_len hrk hD_le hpar_p hall_ge hge
          hslot_ω hJ hJne hJp₁ hJp₂



end LeanNbadet.Determinize.Soundness
