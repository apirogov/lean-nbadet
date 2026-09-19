import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.MacroState
import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.Correctness.ProfileTheory
import LeanNbadet.Determinize.Correctness.RankTree

/-!
# The seam-context bundle (M4.4c B-phase)

The B/C seam blocks of `step_profile_mono` and their σ rework are proved ONCE
against a bundle of rank-bridge facts between two components: the survivor
floor, the dense-rank bound and the classify-default.  The identity side
instantiates the bundle inside `step_profile_mono`; the σ side (the δ-phase)
instantiates it at the mergedEntry level, so the seam blocks assume nothing
about the old side.
-/

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ### B1: the root case -/

/-- **The root-seam profileLEk (M4.4c B1, was the 64-line root case inside
    `h_gek`).**  If `p` is a root of `c` with `k ≤ c.rank p`, and `u` is a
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
          simp at this
          exact this
        rw [h_h]
    show profileLT (kcut k (a_head :: A_rest)) (kcut k [↑(c.rank p)]) ∨
         kcut k (a_head :: A_rest) = kcut k [↑(c.rank p)]
    rw [kcut_singleton, hkc_eq]
    exact Or.inl (profileLT_cons_singleton t (by omega))
  · -- head ≥ k: the kcut is the singleton [a_head]; compare singletons.
    have h_kc : kcut k (a_head :: A_rest) = [a_head] := by
      unfold kcut
      have hd : decide (a_head < k) = false := by simp; omega
      simp only [List.takeWhile_cons,  List.dropWhile_cons, hd]
      simp
    show profileLT (kcut k (a_head :: A_rest)) (kcut k [↑(c.rank p)]) ∨
         kcut k (a_head :: A_rest) = kcut k [↑(c.rank p)]
    rw [h_kc, kcut_singleton]
    by_cases h_eq : a_head = (c.rank p : ℕ)
    · exact Or.inr (by rw [h_eq])
    · exact Or.inl (profileLT_cons_singleton [] (by omega))

/-- **The boundary-parent seam profileLEk (M4.4c B2, was the 127-line Case A
    inside `h_gek`).**  If `p` has parent `parent_p` with
    `rank parent_p < k`, and `u` is a survivor of `c` at σ-id `J ∈ [2p, 2p+1]`
    with the survivor floor `k ≤ c₁.rank u` and the rank bound
    `c₁.rank u ≤ c.rank p`, then
    `profileLEk k (rp c₁ u) (rp c parent_p ++ [c.rank p])`.
    The boundary step: `c₁.parent u = some (ψ parent_p)` (the (η) fact, from
    the window-minimality (ε)/(ζ)), so `rp c₁ u` extends `rp c₁ (ψ parent_p)`
    by the ≥k boundary rank `c₁.rank u`; both chains are all-<k (the (θ)
    chain via `cross_component_profileLEk_chain`), so the k-cut comparison
    reduces to the chain's `profileLEk` with the ≥k boundary ranks appended.
    Generic over the old side: the ψ-package and the rank bridge are
    hypotheses, so the σ-side instantiation (M4.4c δ-phase) supplies its own
    bridge. -/
lemma profileLEk_boundary_of_parent_lt_k {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (parent_p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (h_arity : c₁.arity = (normalize (prune (step nba c x)).slice).length)
    (hc1_rank_ns : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (prune (step nba c x)).slice).get
        ⟨i'.val, (by rw [← h_arity]; exact i'.isLt)⟩).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_val : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (rc_survives_position nba c x k j' hdom hjk').choose)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hpar_p : c.parent p = some parent_p)
    (hq_k : (c.rank parent_p : ℕ) < k)
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ))
    (hu_mem : u.val < (prune (step nba c x)).slice.length)
    (hu_sigma : u.val = (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2*(p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2*(p:ℕ)+1)
    (hu_raw_r : ((prune (step nba c x)).slice[u.val]'hu_mem).r ≤ (c.rank p : ℕ)) :
    profileLEk k (rankProfile c₁ u)
      (rankProfile c parent_p ++ [(c.rank p : ℕ)]) := by
  let ps := step nba c x
  let pr := prune ps
  let ns := normalize pr.slice
  have hns_len : ns.length = pr.slice.length := normalize_length pr.slice
  have hu_ns : u.val < ns.length := hns_len ▸ hu_mem
  have hdisj_ps := step_pairwise_disjoint nba c x
  -- (α) step-index bounds for the RC entries at 2p+1 and 2q+1
  have hq21 : 2*(parent_p:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  -- (β) RC(q)'s survivor slot (exists: rank q < k ≤ domRank)
  obtain ⟨ψq_idx, hψq_len, hψq_s, hψq_r⟩ :=
    rc_survives_position_exact nba c x k parent_p hdom hq_k
  have hrcq_s : ((step nba c x)[2*(parent_p:ℕ)+1]'hq21).s
      = rightChild nba c parent_p x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x parent_p hq21)
  have hne_rcq : ((step nba c x)[2*(parent_p:ℕ)+1]'hq21).s.Nonempty := by
    rw [hrcq_s, ← hψq_s]
    exact prune_keeps_nonempty ps _
      (List.get_mem _ _)
  -- (γ) survivor-slot identifications (σ-form)
  have hψq_sigma : (ψ parent_p).val =
      ((ps.take (2*(parent_p:ℕ)+1)).filter (·.s.Nonempty)).length := by
    have hval : (ψ parent_p).val =
        (rc_survives_position nba c x k parent_p hdom hq_k).choose := by
      exact hψ_val parent_p hq_k
    have hch := rc_survives_position nba c x k parent_p hdom hq_k
    have hchoose_eq : hch.choose =
        ((ps.take (2*(parent_p:ℕ)+1)).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count ps hdisj_ps (2*(parent_p:ℕ)+1) hq21 hne_rcq
        hch.choose hch.choose_spec.choose
        ((hch.choose_spec.choose_spec.1).trans hrcq_s.symm)
    rw [hval, hchoose_eq]
  -- (δ) position order: u < ψ q
  have h_p_lt_q : (p:ℕ) < (parent_p:ℕ) := parent_right_of c hpar_p
  have hu_lt_ψq : u.val < (ψ parent_p).val := by
    rw [hu_sigma, hψq_sigma]
    exact filter_nonempty_position_lt ps J (2*(parent_p:ℕ)+1)
      hJ hq21 (by omega) hJne
  -- (ε) window bound: every step-entry in (2p+1, 2q+1) has rank ≥ rank p
  have hpool_p : (c.rank p : ℕ) < poolSize := Fin.isLt _
  have hB_win : ∀ (j : ℕ), J < j → j < 2*(parent_p:ℕ)+1 →
      ∀ hj : j < (step nba c x).length,
      (c.rank p : ℕ) ≤ ((step nba c x)[j]'hj).r := by
    intro j hj₁ hj₂ hj
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · -- even: j = 2*(j/2), the LC(j/2) entry, rank poolSize + j/2 > rank p
      have hr_arity : j / 2 < c.arity := by
        have h1 : j / 2 ≤ (parent_p:ℕ) := by omega
        exact Nat.lt_of_le_of_lt h1 parent_p.isLt
      rw [step_getElem_rank_leftChild nba c x j hj hmod hr_arity]
      omega
    · -- odd: j = 2*(j/2) + 1, the RC(j/2) entry, rank = rank (j/2) ≥ rank p
      have hr_arity : j / 2 < c.arity := by
        have h1 : j / 2 ≤ (parent_p:ℕ) := by omega
        exact Nat.lt_of_le_of_lt h1 parent_p.isLt
      rw [step_getElem_rank_rightChild nba c x j hj hmod hr_arity]
      by_cases hkp : j / 2 = p
      · rw [show (⟨j / 2, hr_arity⟩ : Fin c.arity) = p from
          Fin.ext (by omega)]
      · have hpi := parent_interval c hpar_p
          (k := ⟨j / 2, hr_arity⟩) (by simp only []; omega)
          (by simp only []; omega)
        simpa using hpi
  -- (ζ) minimality: every slot strictly between u and ψ q has rank ≥ rank p
  have hmin : ∀ (k' : Fin c₁.arity), (u:ℕ) < k' → (k':ℕ) < (ψ parent_p).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ) := by
    intro k' h1 h2
    have hc1_pr' : c₁.arity = pr.slice.length := h_arity.trans hns_len
    have hk'_len : (k':ℕ) < pr.slice.length := by rw [← hc1_pr']; exact k'.isLt
    have hu_len : u.val < pr.slice.length := hu_mem
    have hfloor := prune_slice_rank_ge_between_slots ps hdisj_ps (c.rank p : ℕ)
      J (2*(parent_p:ℕ)+1) hJ hq21 (by omega) hne_rcq hB_win
      (k':ℕ) hk'_len (by rw [← hu_sigma]; omega) (by rw [← hψq_sigma]; omega)
    have hpr_le : ((prune ps).slice[u.val]'hu_len).r
        ≤ ((prune ps).slice[(k':ℕ)]'hk'_len).r :=
      Nat.le_trans hu_raw_r hfloor
    -- order iso: pr-rank ≤ ⟹ comp-rank ≤
    have hcomp_u : (c₁.rank u : ℕ) = (ns.get ⟨u.val, hu_ns⟩).r := hc1_rank_ns u
    have hcomp_k' : (c₁.rank k' : ℕ) =
        (ns.get ⟨(k':ℕ), (by rw [← h_arity]; exact k'.isLt)⟩).r :=
      hc1_rank_ns k'
    have hiso := normalize_rank_le_iff pr.slice u.val (k':ℕ) hu_len hk'_len h_inj
    rw [hcomp_u, hcomp_k']
    exact hiso.mp hpr_le
  -- (η) the boundary-parent fact
  have hpar_u : c₁.parent u = some (ψ parent_p) :=
    parent_eq_some c₁ hu_lt_ψq
      (by have := hψ_rank parent_p hq_k; omega)
      hmin
  -- (θ) the profile argument
  have h_chain_q : profileLEk k (rankProfile c₁ (ψ parent_p))
      (rankProfile c parent_p) :=
    cross_component_profileLEk_chain c c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays
      k parent_p hq_k
  have h_elems_le := @rankProfile_elems_le Q
  -- both chains are all-<k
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
  -- k-cut identifications: the chains are all-<k, so their k-cuts are
  -- the chains themselves; the appended ≥k boundary ranks are included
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
/-- **The ψ-position fact (M4.4c, was a 25-line ∀-block inside `h_gek`'s (ε)
    plus four single-position unpack dances elsewhere).**  For a rank-<k
    position `j`, the ψ-slot's σ-id equals the nonempty-filter count of the
    step-prefix up to `2j+1` (the RC(j) survivor slot). -/
lemma psi_sigma_of_lt_k {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_val : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (rc_survives_position nba c x k j' hdom hjk').choose)
    (j : Fin c.arity) (hjk : (c.rank j : ℕ) < k) :
    (ψ j : ℕ) = (((step nba c x).take (2*(j:ℕ)+1)).filter (·.s.Nonempty)).length := by
  let ps := step nba c x
  have hdisj_ps := step_pairwise_disjoint nba c x
  have hj21 : 2*(j:ℕ)+1 < ps.length := by
    rw [step_length nba c x]; omega
  have hrcj_s : (ps[2*(j:ℕ)+1]'hj21).s = rightChild nba c j x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x j hj21)
  have hne_rcj : (ps[2*(j:ℕ)+1]'hj21).s.Nonempty := by
    have hmem_j : (ps[2*(j:ℕ)+1]'hj21) ∈ ps := List.getElem_mem hj21
    have hrj_r : (ps[2*(j:ℕ)+1]'hj21).r = (c.rank j : ℕ) :=
      congrArg PreEntry.r (step_entry_rightChild nba c x j hj21)
    have hne' := nonempty_of_rank_lt_domRank ps
      (ps[2*(j:ℕ)+1]'hj21) hmem_j
      (by rw [hrj_r]; exact hjk.trans_le hdom)
    exact hne'
  have hval : (ψ j).val =
      (rc_survives_position nba c x k j hdom hjk).choose := by
    show (ψ j).val =
      (rc_survives_position nba c x k j hdom hjk).choose
    exact hψ_val j hjk
  have hch := rc_survives_position nba c x k j hdom hjk
  have hchoose_eq : hch.choose =
      ((ps.take (2*(j:ℕ)+1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj_ps (2*(j:ℕ)+1) hj21 hne_rcj
      hch.choose hch.choose_spec.choose
      ((hch.choose_spec.choose_spec.1).trans hrcj_s.symm)
  rw [hval, hchoose_eq]

/-- **The (δ)-exclusion (M4.4c B3a, was the 169-line `hexcl` inside `h_gek`'s
    regime (i)).**  No position strictly between `p` and `t₀` has rank < k.
    Such a position's RC-entry survives at the ψ-slot with σ-id = its filter
    count; the classify-default on the slot (rank < k < domRank) yields either
    an old position `m` with `ψ m = ψ z'` (slot-injection), pinned to
    `(p, t₀)` by σ-monotonicity and excluded by `hq_k` / `parent_interval` /
    `hexcl_t₀`, or a fresh slot whose value (≥ poolSize) contradicts
    `rank z' < k ≤ rank p < poolSize`.  Generic over the old side. -/
lemma gek_no_lt_k_in_gap {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (parent_p : Fin c.arity) (t₀ : Fin c.arity)
    (u : Fin c₁.arity) (J : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_val : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (rc_survives_position nba c x k j' hdom hjk').choose)
    (hψ_pr_lt : ∀ j' : Fin c.arity, (c.rank j' : ℕ) < k →
      (ψ j').val < (prune (step nba c x)).slice.length)
    (hψ_r_exact : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      ((prune (step nba c x)).slice.get
        ⟨(ψ j').val, hψ_pr_lt j' hjk'⟩).r = (c.rank j' : ℕ))
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hpar_p : c.parent p = some parent_p)
    (hq_ge : k ≤ (c.rank parent_p : ℕ))
    (hexcl_t₀ : ∀ m : Fin c.arity, (parent_p:ℕ) < (m:ℕ) → (m:ℕ) < (t₀:ℕ) →
      k ≤ (c.rank m : ℕ))
    (hge : k ≤ (c.rank p : ℕ))
    (hu_sigma : u.val = (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2*(p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2*(p:ℕ)+1)
    (hψt0_sigma : (ψ t₀).val =
      (((step nba c x).take (2*(t₀:ℕ)+1)).filter (·.s.Nonempty)).length) :
    ∀ z' : Fin c.arity, (p:ℕ) < (z':ℕ) → (z':ℕ) < (t₀:ℕ) →
      ¬ (c.rank z' : ℕ) < k := by
  let ps := step nba c x
  let pr := prune ps
  have hdisj_ps := step_pairwise_disjoint nba c x
  have hq21 : 2*(t₀:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  intro z' hz'₁ hz'₂ hz'_lt_k
  -- ψ z' is a survivor slot with rank = rank z' < k
  have hz21 : 2*(z':ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hrcz'_s : ((step nba c x)[2*(z':ℕ)+1]'hz21).s
      = rightChild nba c z' x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x z' hz21)
  have hrj0'' : ((step nba c x)[2*(z':ℕ)+1]'hz21).r
      = (c.rank z' : ℕ) :=
    congrArg PreEntry.r (step_entry_rightChild nba c x z' hz21)
  have hne_rcz' : ((step nba c x)[2*(z':ℕ)+1]'hz21).s.Nonempty := by
    rw [hrcz'_s]
    have hdom_lt : ((step nba c x)[2*(z':ℕ)+1]'hz21).r
        < (prune ps).domRank := by
      rw [hrj0'']; exact Nat.lt_of_lt_of_le hz'_lt_k hdom
    show (⟨rightChild nba c z' x, (c.rank z' : ℕ)⟩ :
          PreEntry Q).s.Nonempty
    have hmem_z : ((step nba c x)[2*(z':ℕ)+1]'hz21) ∈ ps :=
      List.getElem_mem hz21
    have hne' := nonempty_of_rank_lt_domRank ps
      ((step nba c x)[2*(z':ℕ)+1]'hz21) hmem_z hdom_lt
    rw [hrcz'_s] at hne'
    exact hne'
  have hψz'_sigma : (ψ z').val =
      ((ps.take (2*(z':ℕ)+1)).filter (·.s.Nonempty)).length := by
    have hval : (ψ z').val =
        (rc_survives_position nba c x k z' hdom hz'_lt_k).choose := by
      exact hψ_val z' hz'_lt_k
    have hch := rc_survives_position nba c x k z' hdom hz'_lt_k
    have hchoose_eq : hch.choose =
        ((ps.take (2*(z':ℕ)+1)).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count ps hdisj_ps (2*(z':ℕ)+1) hz21 hne_rcz'
        hch.choose hch.choose_spec.choose
        ((hch.choose_spec.choose_spec.1).trans hrcz'_s.symm)
    rw [hval, hchoose_eq]
  have huz'_lt : u.val < (ψ z').val := by
    rw [hu_sigma, hψz'_sigma]
    exact filter_nonempty_position_lt ps J (2*(z':ℕ)+1)
      hJ hz21 (by omega) hJne
  -- (δ) finish: classify the slot ψ z' (rank < k) to a position m
  -- with c.rank m = rank z' < k; slot-injection gives ψ m = ψ z',
  -- σ-order then pins m ∈ (p, t₀), and hexcl_t₀/parent_interval/
  -- hq_k exclude every subcase — contradicting rank m < k.
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < (step nba c x).length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    filter_count_mono (step nba c x)
  have hψz'_lt_ψt0 : (ψ z' : ℕ) < (ψ t₀ : ℕ) := by
    rw [hψz'_sigma, hψt0_sigma]
    exact filter_nonempty_position_lt ps (2*(z':ℕ)+1) (2*(t₀:ℕ)+1)
      hz21 hq21 (by omega) hne_rcz'
  -- the ψ z' slot's rank is < k (via hψ_r_exact)
  have hψz'_pr_lt : (pr.slice[(ψ z').val]'(hψ_pr_lt z' hz'_lt_k)).r
      = (c.rank z' : ℕ) := hψ_r_exact z' hz'_lt_k
  rcases hclassify (ψ z').val
    (hψ_pr_lt z' hz'_lt_k) (by rw [hψz'_pr_lt]; exact hz'_lt_k)
    with ⟨m, hm_rk⟩ | hfresh
  · have hm_lt_k : (c.rank m : ℕ) < k := by
      rw [← hm_rk, hψz'_pr_lt]; exact hz'_lt_k
    have h_psi_m_pr : (pr.slice[(ψ m).val]'(hψ_pr_lt m hm_lt_k)).r
      = (c.rank m : ℕ) := hψ_r_exact m hm_lt_k
    have h_psi_m_eq : (ψ m : ℕ) = (ψ z' : ℕ) := by
      by_contra hne_km
      exact h_inj (ψ m).val (ψ z').val (hψ_pr_lt m hm_lt_k)
        (hψ_pr_lt z' hz'_lt_k) hne_km
        (by rw [h_psi_m_pr, hm_rk])
    -- helper: the RC(m) entry is nonempty (rank m < k ≤ domRank)
    have hmne : ∀ (hm21 : 2*(m:ℕ)+1 < (step nba c x).length),
        ((step nba c x)[2*(m:ℕ)+1]'hm21).s.Nonempty := by
      intro hm21
      have hrcm_s : ((step nba c x)[2*(m:ℕ)+1]'hm21).s
          = rightChild nba c m x :=
        congrArg PreEntry.s (step_entry_rightChild nba c x m hm21)
      rw [hrcm_s]
      have hrk_m : ((step nba c x)[2*(m:ℕ)+1]'hm21).r
          = (c.rank m : ℕ) :=
        congrArg PreEntry.r (step_entry_rightChild nba c x m hm21)
      have hmem_m : ((step nba c x)[2*(m:ℕ)+1]'hm21) ∈ ps :=
        List.getElem_mem hm21
      have hne_m := nonempty_of_rank_lt_domRank ps
        ((step nba c x)[2*(m:ℕ)+1]'hm21) hmem_m
        (by rw [hrk_m]; exact hm_lt_k.trans_le hdom)
      rw [hrcm_s] at hne_m
      exact hne_m
    have hbound_m : 2*(m:ℕ)+1 < (step nba c x).length :=
      (List.getElem?_eq_some_iff.mp
        (step_getElem?_rightChild nba c x m)).choose
    have hψm_sigma : (ψ m).val =
        ((ps.take (2*(m:ℕ)+1)).filter (·.s.Nonempty)).length :=
      psi_sigma_of_lt_k nba c c₁ x k hdom ψ hψ_val m hm_lt_k
    have hψm_lt_ψt0 : (ψ m : ℕ) < (ψ t₀ : ℕ) := by rw [h_psi_m_eq]; exact hψz'_lt_ψt0
    have hu_lt_ψm : u.val < (ψ m : ℕ) := by rw [h_psi_m_eq]; exact huz'_lt
    -- m < t₀: if m ≥ t₀ then σ(2t₀+1) ≤ σ(2m+1) = ψ m < ψ t₀ — contra
    have h_m_lt_t0 : (m : ℕ) < (t₀ : ℕ) := by
      by_contra hge
      have hm21 : 2*(m:ℕ)+1 < (step nba c x).length := by
        rw [step_length nba c x]; omega
      have hσ_mono := hcount_mono (2*(t₀:ℕ)+1) (2*(m:ℕ)+1) (by omega) hm21
      rw [← hψt0_sigma] at hσ_mono
      rw [show ((ps.take (2*(m:ℕ)+1)).filter (·.s.Nonempty)).length = (ψ m : ℕ) from
          (hψm_sigma : (ψ m).val =
            ((ps.take (2*(m:ℕ)+1)).filter (·.s.Nonempty)).length).symm] at hσ_mono
      omega
    -- m > p: if m ≤ p then σ(2m+1) ≤ σ(2p+1) = u ≤ ψ z' = ψ m — contra
    have h_m_gt_p : (p : ℕ) < (m : ℕ) := by
      by_contra hle
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
      · exfalso
        have hσ_mono := hcount_mono (2*(m:ℕ)+1) J (by omega) hJ
        rw [show ((ps.take (2*(m:ℕ)+1)).filter (·.s.Nonempty)).length = (ψ m : ℕ) from
            (hψm_sigma : (ψ m).val =
              ((ps.take (2*(m:ℕ)+1)).filter (·.s.Nonempty)).length).symm] at hσ_mono
        rw [← hu_sigma] at hσ_mono
        omega
      · exfalso
        have hmp : m = p := Fin.eq_of_val_eq heq
        rw [hmp] at hm_lt_k
        omega
    -- m ∈ (p, t₀): excluded by hq_k (m = parent_p), parent_interval
    -- (p < m < parent_p), hexcl_t₀ (parent_p ≤ m < t₀)
    by_cases hmp : (m : ℕ) = (parent_p : ℕ)
    · have hme : m = parent_p := Fin.eq_of_val_eq hmp
      rw [hme] at hm_lt_k
      have hq := hq_ge
      omega
    rcases Nat.lt_or_ge (m : ℕ) (parent_p : ℕ) with hmlt | hmge
    · have h_rk_p_le_m := parent_interval c hpar_p
        (k := m) (by omega) (by omega)
      -- hm_rk is about the ψ z' slot; h_psi_m_pr is about the ψ m
      -- slot; slot-injection (h_psi_m_eq) identifies them.
      have hrk_p_le_m : (c.rank p : ℕ) ≤ (c.rank m : ℕ) :=
        h_rk_p_le_m
      have hpr_m : pr.slice[(ψ m).val].r = (c.rank m : ℕ) :=
        h_psi_m_pr
      omega
    · have hexcl' := hexcl_t₀ m (by omega) (by omega)
      omega
  · -- fresh: the slot's value equals the old name
    -- c.rank z' < poolSize — contradicts hfresh
    have hfresh' : poolSize ≤ (pr.slice[(ψ z').val]'
        (hψ_pr_lt z' hz'_lt_k)).r := hfresh
    omega

/-- **The witness-slot extractor (M4.4c, was two inline `hpin` copies inside
    `h_gek`'s regimes (i)/(ii)).**  A surviving pr-entry carrying the set of a
    nonempty step entry at index `i` yields a slot `z` with `u ≤ z`, `z` at
    the σ-id `σ(i)` of the entry, and `c₁.rank z ≤ e'.r` (the dense rank only
    shrinks). -/
lemma survivor_slot_witness {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol)
    (u : Fin c₁.arity) (i : ℕ)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (h_arity : c₁.arity = (normalize (prune (step nba c x)).slice).length)
    (hc1_rank_ns : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (prune (step nba c x)).slice).get
        ⟨i'.val, (by rw [← h_arity]; exact i'.isLt)⟩).r)
    (hi : i < (step nba c x).length)
    (hne_i : ((step nba c x)[i]'hi).s.Nonempty)
    (hu_le : u.val ≤ (((step nba c x).take i).filter (·.s.Nonempty)).length)
    (e' : PreEntry Q)
    (he'mem : e' ∈ (prune (step nba c x)).slice)
    (he's : e'.s = ((step nba c x)[i]'hi).s) :
    ∃ z : Fin c₁.arity, u.val ≤ z.val ∧
      z.val = (((step nba c x).take i).filter (·.s.Nonempty)).length ∧
      (c₁.rank z : ℕ) ≤ e'.r := by
  let ps := step nba c x
  let pr := prune ps
  have hdisj_ps := step_pairwise_disjoint nba c x
  have hc1_pr : c₁.arity = pr.slice.length := h_arity.trans (normalize_length pr.slice)
  obtain ⟨a, ha, ha_s, ha_count⟩ := prune_slice_getElem_of_nonempty ps i hi hne_i
  obtain ⟨m, hm, hme'⟩ := List.mem_iff_getElem.mp he'mem
  have hsame : ((prune ps).slice[m]'hm).s = ((prune ps).slice[a]'ha).s := by
    rw [hme', he's, ha_s]
  have hma : m = a := prune_slice_set_injective ps hdisj_ps m a hm ha hsame
  subst hma
  have hme'2 : ((prune ps).slice[m]'ha) = e' := hme'
  have hNS : ((normalize pr.slice)[m]'(by rw [normalize_length pr.slice]; exact ha)).r
      ≤ ((prune ps).slice[m]'ha).r := normalize_dense_rank_le pr.slice m ha
        h_inj
  have hz_arity : m < c₁.arity := by rw [hc1_pr]; exact ha
  have hrk : (c₁.rank (⟨m, hz_arity⟩ : Fin c₁.arity) : ℕ)
      = ((normalize pr.slice)[m]'(by rw [normalize_length pr.slice]; exact ha)).r :=
    hc1_rank_ns (⟨m, hz_arity⟩ : Fin c₁.arity)
  refine ⟨⟨m, hz_arity⟩, ?_, ?_, ?_⟩
  · show u.val ≤ m
    rw [ha_count]; exact hu_le
  · show (⟨m, hz_arity⟩ : Fin c₁.arity).val = _
    exact ha_count
  · rw [hrk]
    calc ((normalize pr.slice)[m]'(by rw [normalize_length pr.slice]; exact ha)).r
        ≤ ((prune ps).slice[m]'ha).r := hNS
      _ = e'.r := by rw [hme'2]

end LeanNbadet.Determinize.Soundness
