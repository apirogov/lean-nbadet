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
end LeanNbadet.Determinize.Soundness
