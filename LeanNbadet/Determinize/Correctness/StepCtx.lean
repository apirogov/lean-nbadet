import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.MacroState
import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.MergeTheory
import LeanNbadet.Determinize.Normalize
import LeanNbadet.Determinize.PruneFacts
import LeanNbadet.Determinize.ComponentOf
import LeanNbadet.Determinize.Correctness.ProfileTheory
import LeanNbadet.Determinize.Correctness.RankTree
import LeanNbadet.Determinize.Correctness.Hpsi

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
lemma profileLEk_boundary_of_parent_lt_k {poolSize poolSize₁ : ℕ} [Fintype Q]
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
    (hmin_window : ∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ parent_p).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ)) :
    profileLEk k (rankProfile c₁ u)
      (rankProfile c parent_p ++ [(c.rank p : ℕ)]) := by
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

/-- **The boundary slot facts (M4.4c, the identity glue for B2).**  For every
    parent `q` of `p` with rank `< k`, the survivor slot `u` (at σ-id
    `J ∈ [2p, 2p+1]`, nonempty entry) sits strictly left of `ψ q` and is
    window-minimal: every slot in `(u, ψ q)` has rank `≥ c₁.rank u`.  This is
    the old B2 opening (α)–(ζ): the σ-id identifications, the position order,
    the window bound `(ε)` and the minimality `(ζ)`.  Identity-form (σ-count
    identifications); the σ pipeline derives the same pair from its slot map. -/
lemma boundary_facts_of_survivor_slot {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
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
    (hu_mem : u.val < (prune (step nba c x)).slice.length)
    (hu_sigma : u.val = (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2*(p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2*(p:ℕ)+1)
    (hu_raw_r : ((prune (step nba c x)).slice[u.val]'hu_mem).r ≤ (c.rank p : ℕ))
    (q : Fin c.arity) (hpar_p : c.parent p = some q)
    (hq_k : (c.rank q : ℕ) < k) :
    u.val < (ψ q).val ∧
    (∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ)) := by
  let ps := step nba c x
  let pr := prune ps
  let ns := normalize pr.slice
  have hns_len : ns.length = pr.slice.length := normalize_length pr.slice
  have hu_ns : u.val < ns.length := hns_len ▸ hu_mem
  have hdisj_ps := step_pairwise_disjoint nba c x
  -- (α) step-index bounds for the RC entries at 2p+1 and 2q+1
  have hq21 : 2*(q:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  -- (β) RC(q)'s survivor slot (exists: rank q < k ≤ domRank)
  obtain ⟨ψq_idx, hψq_len, hψq_s, hψq_r⟩ :=
    rc_survives_position_exact nba c x k q hdom hq_k
  have hrcq_s : ((step nba c x)[2*(q:ℕ)+1]'hq21).s
      = rightChild nba c q x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x q hq21)
  have hne_rcq : ((step nba c x)[2*(q:ℕ)+1]'hq21).s.Nonempty := by
    rw [hrcq_s, ← hψq_s]
    exact prune_keeps_nonempty ps _
      (List.get_mem _ _)
  -- (γ) survivor-slot identifications (σ-form)
  have hψq_sigma : (ψ q).val =
      ((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length := by
    have hval : (ψ q).val =
        (rc_survives_position nba c x k q hdom hq_k).choose := by
      exact hψ_val q hq_k
    have hch := rc_survives_position nba c x k q hdom hq_k
    have hchoose_eq : hch.choose =
        ((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count ps hdisj_ps (2*(q:ℕ)+1) hq21 hne_rcq
        hch.choose hch.choose_spec.choose
        ((hch.choose_spec.choose_spec.1).trans hrcq_s.symm)
    rw [hval, hchoose_eq]
  -- (δ) position order: u < ψ q
  have h_p_lt_q : (p:ℕ) < (q:ℕ) := parent_right_of c hpar_p
  have hu_lt_ψq : u.val < (ψ q).val := by
    rw [hu_sigma, hψq_sigma]
    exact filter_nonempty_position_lt ps J (2*(q:ℕ)+1)
      hJ hq21 (by omega) hJne
  -- (ε) window bound: every step-entry in (J, 2q+1) has rank ≥ rank p
  have hB_win : ∀ (j : ℕ), J < j → j < 2*(q:ℕ)+1 →
      ∀ hj : j < (step nba c x).length,
      (c.rank p : ℕ) ≤ ((step nba c x)[j]'hj).r := by
    intro j hj₁ hj₂ hj
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · -- even: j = 2*(j/2), the LC(j/2) entry, rank poolSize + j/2 > rank p
      have hr_arity : j / 2 < c.arity := by
        have h1 : j / 2 ≤ q := by omega
        exact Nat.lt_of_le_of_lt h1 q.isLt
      rw [step_getElem_rank_leftChild nba c x j hj hmod hr_arity]
      omega
    · -- odd: j = 2*(j/2) + 1, the RC(j/2) entry, rank = rank (j/2) ≥ rank p
      have hr_arity : j / 2 < c.arity := by
        have h1 : j / 2 ≤ q := by omega
        exact Nat.lt_of_le_of_lt h1 q.isLt
      rw [step_getElem_rank_rightChild nba c x j hj hmod hr_arity]
      by_cases hkp : j / 2 = p
      · rw [show (⟨j / 2, hr_arity⟩ : Fin c.arity) = p from
          Fin.ext (by omega)]
      · have hpi := parent_interval c hpar_p
          (k := ⟨j / 2, hr_arity⟩) (by simp only []; omega)
          (by simp only []; omega)
        simpa using hpi
  -- (ζ) minimality: every slot strictly between u and ψ q has rank ≥ rank p
  refine ⟨hu_lt_ψq, ?_⟩
  intro k' h1 h2
  have hc1_pr' : c₁.arity = pr.slice.length := h_arity.trans hns_len
  have hk'_len : (k':ℕ) < pr.slice.length := by rw [← hc1_pr']; exact k'.isLt
  have hu_len : u.val < pr.slice.length := hu_mem
  have hfloor := prune_slice_rank_ge_between_slots ps hdisj_ps (c.rank p : ℕ)
    J (2*(q:ℕ)+1) hJ hq21 (by omega) hne_rcq hB_win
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
  · show u.val ≤ ωs.ω m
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
    survivor position `σ(2j+1) = #(nonempty in take (2j+1))` carries exactly
    the rank `c.rank j` (ranks below `domRank` are never consolidated).  This
    is the anchor fact for the slot map's right-anchored strictness: the
    `< k` entry sits at a known pruned position. -/
lemma prune_survivor_rank_at_count {poolSize : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) (k : ℕ)
    (j : Fin c.arity)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (hjk : (c.rank j : ℕ) < k)
    (hj21 : 2*(j:ℕ)+1 < (step nba c x).length) :
    ∃ (hm : (((step nba c x).take (2*(j:ℕ)+1)).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take (2*(j:ℕ)+1)).filter (·.s.Nonempty)).length, hm⟩).r
        = (c.rank j : ℕ) := by
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k j hdom hjk
  have hrc_s : ((step nba c x)[2*(j:ℕ)+1]'hj21).s = rightChild nba c j x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x j hj21)
  have hne : ((step nba c x)[2*(j:ℕ)+1]'hj21).s.Nonempty := by
    rw [hrc_s, ← hs]
    exact prune_keeps_nonempty (step nba c x) _ (List.get_mem _ _)
  have hpos : idx = (((step nba c x).take (2*(j:ℕ)+1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count (step nba c x)
      (step_pairwise_disjoint nba c x) (2*(j:ℕ)+1) hj21 hne idx hidx
      (hs.trans hrc_s.symm)
  refine ⟨hpos ▸ hidx, ?_⟩
  have hFin : (⟨(((step nba c x).take (2*(j:ℕ)+1)).filter (·.s.Nonempty)).length,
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
    (ht₀_ge : (parent_p:ℕ) ≤ (t₀:ℕ))
    (ht₀_k : (c.rank t₀ : ℕ) < k)
    (hexcl_t₀ : ∀ m : Fin c.arity, (parent_p:ℕ) < (m:ℕ) → (m:ℕ) < (t₀:ℕ) →
      k ≤ (c.rank m : ℕ))
    (hchild_ge : (parent_p:ℕ) ≤ (child:ℕ))
    (hchild_lt : (child:ℕ) < (t₀:ℕ))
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
      (ψ j').val = ωs.ω (((step nba c x).take (2*(j':ℕ)+1)).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2*(p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2*(p:ℕ)+1) :
    profileLEk k (rankProfile c₁ u)
      (rankProfile c parent_p ++ [(c.rank p : ℕ)]) := by
  let ps := step nba c x
  let pr := prune ps
  have h_elems_le := @rankProfile_elems_le Q
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    filter_count_mono ps
  -- (α) the RC(t₀) survivor anchor: the pruned entry at σ(2t₀+1) has rank t₀
  have hq21 : 2*(t₀:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hψt0_sigma : (ψ t₀).val =
      ωs.ω ((ps.take (2*(t₀:ℕ)+1)).filter (·.s.Nonempty)).length :=
    hψ_img t₀ ht₀_k
  obtain ⟨hct₀, ht₀rank⟩ :=
    prune_survivor_rank_at_count nba c x k t₀ hdom ht₀_k hq21
  -- (γ) position order: u < ψ t₀ (right-anchored strictness at the anchor)
  have h_p_lt_t0 : (p:ℕ) < (t₀:ℕ) :=
    Nat.lt_of_lt_of_le (parent_right_of c hpar_p) ht₀_ge
  obtain ⟨haJ, haJ_len, -, haJ_count⟩ :=
    prune_slice_getElem_of_nonempty ps J hJ hJne
  have huJ_len : ((ps.take J).filter (·.s.Nonempty)).length
      < (prune ps).slice.length := haJ_count ▸ haJ_len
  have hu_lt_ψt0 : u.val < (ψ t₀).val := by
    rw [hslot_ω, hψt0_sigma]
    exact ωs.noskip_at ⟨_, huJ_len⟩ ⟨_, hct₀⟩
      (filter_nonempty_position_lt ps J (2*(t₀:ℕ)+1) hJ hq21 (by omega) hJne)
      (lt_of_eq_of_lt ht₀rank ht₀_k)
  have hu_lt_ψt0' : (u:ℕ) < (ψ t₀ : ℕ) := hu_lt_ψt0
  -- (δ)+(ζ) c₁-side exclusion: every slot in (u, ψ t₀) has rank ≥ k —
  -- via the pipeline prelude (a <k slot has a <k pruned position in the
  -- slot map's image) and the shared classify/pinning core
  have hexcl_c1 : ∀ j' : Fin c₁.arity, (u:ℕ) < (j':ℕ) →
      (j':ℕ) < (ψ t₀ : ℕ) → k ≤ (c₁.rank j' : ℕ) := by
    intro j' huj' hj't₀
    by_contra hlt_k
    obtain ⟨l, hl_len, hl_img, hl_r⟩ := hpre_lt_k j' (by omega)
    -- place l in the pruned window [σ(J), σ(2t₀+1))
    have hJl : ((ps.take J).filter (·.s.Nonempty)).length ≤ l := by
      by_contra hgt
      have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
        (Nat.le_of_lt (by omega))
      rw [hl_img, ← hslot_ω] at h1
      omega
    have hlt₀ : l < ((ps.take (2*(t₀:ℕ)+1)).filter (·.s.Nonempty)).length := by
      by_contra hge'
      have h1 := ωs.mono ((ps.take (2*(t₀:ℕ)+1)).filter (·.s.Nonempty)).length l
        (Nat.le_of_not_lt hge')
      rw [← hψt0_sigma, hl_img] at h1
      omega
    -- classify l: its pruned rank < k is some component m's rank, or fresh
    rcases hclassify l hl_len hl_r with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : (c.rank m : ℕ) < k := by rw [← hm_rk]; exact hl_r
      -- the survivor of RC(m) sits at σ(2m+1) with exactly rank m
      have hm21 : 2*(m:ℕ)+1 < (step nba c x).length := by
        rw [step_length nba c x]; omega
      obtain ⟨hmm, hmrank⟩ :=
        prune_survivor_rank_at_count nba c x k m hdom hm_lt_k hm21
      have hlm : l = ((ps.take (2*(m:ℕ)+1)).filter (·.s.Nonempty)).length := by
        by_contra hne
        exact h_inj l ((ps.take (2*(m:ℕ)+1)).filter (·.s.Nonempty)).length
          hl_len hmm hne (by rw [hm_rk]; exact hmrank.symm)
      -- the ψ-order pinnings
      have hψm_img := hψ_img m hm_lt_k
      have hu_lt_ψm : u.val < (ψ m).val := by
        rw [hψm_img, ← hlm, hl_img]; exact huj'
      have hψm_lt_ψt0 : (ψ m : ℕ) < (ψ t₀ : ℕ) := by
        rw [hψm_img, ← hlm, hl_img]; exact hj't₀
      -- m < t₀: else σ(2t₀+1) ≤ l and monotonicity flips the order
      have h_m_lt_t0 : (m:ℕ) < (t₀:ℕ) := by
        by_contra hge2
        have h1 := ωs.mono ((ps.take (2*(t₀:ℕ)+1)).filter (·.s.Nonempty)).length l
          (by rw [hlm]; exact hcount_mono (2*(t₀:ℕ)+1) (2*(m:ℕ)+1) (by omega) hm21)
        rw [← hψt0_sigma, hl_img] at h1
        omega
      -- m > p: else l ≤ σ(J) and monotonicity flips the order
      have h_m_gt_p : (p:ℕ) < (m:ℕ) := by
        by_contra hle
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · exfalso
          have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
            (by rw [hlm]; exact hcount_mono (2*(m:ℕ)+1) J (by omega) hJ)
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
  have hp_lt_pp : (p:ℕ) < (parent_p:ℕ) := parent_right_of c hpar_p
  have hp_lt_child : (p:ℕ) < (child:ℕ) := by omega
  have hc21 : 2*(child:ℕ)+1 < ps.length := by
    rw [step_length nba c x]; omega
  have hrc_child_s : (ps[2*(child:ℕ)+1]'hc21).s
      = rightChild nba c child x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x child hc21)
  have hrj_child : (ps[2*(child:ℕ)+1]'hc21).r = (c.rank child : ℕ) :=
    congrArg PreEntry.r (step_entry_rightChild nba c x child hc21)
  have hmem_child : (ps[2*(child:ℕ)+1]'hc21) ∈ ps := List.getElem_mem hc21
  have hcrux : b ≤ (c.rank child : ℕ) := by
    by_cases hne_rcc : (ps[2*(child:ℕ)+1]'hc21).s.Nonempty
    · -- RC(child) survives on its own
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          (ps[2*(child:ℕ)+1]'hc21) hmem_child hne_rcc
      have hσlt : ωs.ω ((ps.take (2*(child:ℕ)+1)).filter (·.s.Nonempty)).length
          < (ψ t₀ : ℕ) := by
        rw [hψt0_sigma]
        obtain ⟨ha, haa, -, hacnt⟩ :=
          prune_slice_getElem_of_nonempty ps (2*(child:ℕ)+1) hc21 hne_rcc
        have hcc : ((ps.take (2*(child:ℕ)+1)).filter (·.s.Nonempty)).length
            < (prune ps).slice.length := hacnt ▸ haa
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩
          (filter_nonempty_position_lt ps (2*(child:ℕ)+1) (2*(t₀:ℕ)+1)
            hc21 hq21 (by omega) hne_rcc)
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ω nba c c₁ x k
        u (2*(child:ℕ)+1) ωs hω_lt D hD_len hrk hD_le
        hc21 hne_rcc
        (by rw [hslot_ω]
            exact ωs.mono _ _
              (hcount_mono J (2*(child:ℕ)+1) (by omega) hc21))
        e' he'mem he's
      have hzlt : (z:ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσlt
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
        last_nonempty_before ps J (2*(child:ℕ)+1)
          (by omega) hc21 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (2*(child:ℕ)+1)
          (ps[iM]'hiM_len : PreEntry Q)
          (ps[2*(child:ℕ)+1]'hc21)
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
            < ((ps.take (iM+1)).filter (·.s.Nonempty)).length :=
          filter_nonempty_position_lt ps iM (iM+1) hiM_len
            (by omega) (by omega) hxs_get
        have hmono2 := hcount_mono (iM+1) (2*(t₀:ℕ)+1) (by omega) hq21
        have hbcM : ((ps.take iM).filter (·.s.Nonempty)).length
            < ((ps.take (2*(t₀:ℕ)+1)).filter (·.s.Nonempty)).length := by omega
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩ hbcM
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ω nba c c₁ x k
        u iM ωs hω_lt D hD_len hrk hD_le
        hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hzlt : (z:ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσltM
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


/-- **The regime-(ii) seam profileLEk (M4.4c B3c, was the 80-line assembly
    inside `h_gek`'s Case B).**  `parent_p`'s chain is all ≥ k, so the old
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
    (hJp₁ : 2*(p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2*(p:ℕ)+1) :
    profileLEk k (rankProfile c₁ u)
      (rankProfile c parent_p ++ [(c.rank p : ℕ)]) := by
  let ps := step nba c x
  have hdisj_ps := step_pairwise_disjoint nba c x
  have hp_lt_q : (p:ℕ) < (parent_p:ℕ) := parent_right_of c hpar_p
  obtain ⟨r₀, tR, j₀, hrp_old, hj₀_ge, hr₀_eq, hbound_old⟩ :=
    rankProfile_head_le c parent_p
  obtain ⟨h₁, tN, j₁N, hrp_new, hj₁N, hj₁N_eq, hbound_new⟩ :=
    rankProfile_head_le c₁ u
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < (step nba c x).length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    filter_count_mono (step nba c x)
  have hj021 : 2*(j₀:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hrc_j0 : ((step nba c x)[2*(j₀:ℕ)+1]'hj021)
      = ⟨rightChild nba c j₀ x, (c.rank j₀ : ℕ)⟩ :=
    step_entry_rightChild nba c x j₀ hj021
  have h₁_le : h₁ ≤ r₀ := by
    by_cases hne_j0 : ((step nba c x)[2*(j₀:ℕ)+1]'hj021).s.Nonempty
    · have hmem_j0 : ((step nba c x)[2*(j₀:ℕ)+1]'hj021) ∈ ps := by
        rw [hrc_j0]; exact rightChild_rank_is_original nba c j₀ x
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          ((step nba c x)[2*(j₀:ℕ)+1]'hj021) hmem_j0 hne_j0
      -- restate he's in the ps-entry form via hrc_j0
      have he's' : e'.s = (ps[2*(j₀:ℕ)+1]'hj021).s := by
        rw [he's, hrc_j0]
      obtain ⟨z, hzu, -, hzle⟩ := survivor_slot_witness_ω nba c c₁ x k
        u (2*(j₀:ℕ)+1) ωs hω_lt D hD_len hrk hD_le
        hj021 hne_j0
        (by rw [hslot_ω]
            exact ωs.mono _ _
              (hcount_mono J (2*(j₀:ℕ)+1) (by omega) hj021))
        e' he'mem he's'
      have hb := hbound_new z hzu
      have hrj0 : ((step nba c x)[2*(j₀:ℕ)+1]'hj021).r
          = (c.rank j₀ : ℕ) := by rw [hrc_j0]
      omega
    · -- RC(j₀) empty: the nearest survivor absorbs it
      -- (packaged `last_nonempty_before` idiom)
      obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (2*(j₀:ℕ)+1)
          (by omega) hj021 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (2*(j₀:ℕ)+1)
          (ps[iM]'hiM_len : PreEntry Q)
          ((step nba c x)[2*(j₀:ℕ)+1]'hj021)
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
      have hrj0 : ((step nba c x)[2*(j₀:ℕ)+1]'hj021).r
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
      (ψ j').val = ωs.ω (((step nba c x).take (2*(j':ℕ)+1)).filter (·.s.Nonempty)).length)
    (hu_lt_ψ : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      u.val < (ψ q).val)
    (hmin_window : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      ∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ))
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2*(p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2*(p:ℕ)+1) :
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

/-- **The identity adapter for the ≥k seam master (M4.4c).**  The ω-form
    `gek_seam_profileLEk` instantiated with the identity slot map and the
    dense-normalized display slice: the σ-count identifications come from
    `psi_sigma_of_lt_k` and the `hu_sigma` hypothesis, the `< k` prelude
    from the quiet-values ns-bridge, and the per-parent boundary facts from
    `boundary_facts_of_survivor_slot`.  This is the form the old identity
    pipeline (the C-lemmas and `step_profile_mono`'s `h_gek`) consumes. -/
lemma gek_seam_profileLEk_id {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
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
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hquiet : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hu_mem : u.val < (prune (step nba c x)).slice.length)
    (hu_sigma : u.val = (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2*(p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2*(p:ℕ)+1)
    (hu_raw_r : ((prune (step nba c x)).slice[u.val]'hu_mem).r ≤ (c.rank p : ℕ)) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  have hc1_pr : c₁.arity = (prune (step nba c x)).slice.length :=
    h_arity.trans (normalize_length (prune (step nba c x)).slice)
  have hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ) := by
    have h_rank_def : (c₁.rank u : ℕ) =
        ((normalize (prune (step nba c x)).slice).get
          ⟨u.val, (by rw [← h_arity]; exact u.isLt)⟩).r := hc1_rank_ns u
    have h1 := normalize_dense_rank_le (prune (step nba c x)).slice u.val
      hu_mem h_inj
    rw [h_rank_def]
    calc ((normalize (prune (step nba c x)).slice).get
        ⟨u.val, (by rw [← h_arity]; exact u.isLt)⟩).r
        ≤ ((prune (step nba c x)).slice[u.val]'hu_mem).r := by
          convert h1 using 1
          rfl
      _ ≤ (c.rank p : ℕ) := hu_raw_r
  have hω_lt : ∀ m : ℕ, m < (prune (step nba c x)).slice.length →
      (idSlotMap (prune (step nba c x)).slice k).ω m < c₁.arity := by
    intro m hm
    show m < c₁.arity
    omega
  have hD_le : ∀ (m : ℕ) (hm : m < (prune (step nba c x)).slice.length),
      ((normalize (prune (step nba c x)).slice).get
        ⟨(idSlotMap (prune (step nba c x)).slice k).ω m,
          (by rw [← h_arity]; exact hω_lt m hm)⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r := by
    intro m hm
    have h1 := normalize_dense_rank_le (prune (step nba c x)).slice m hm h_inj
    convert h1 using 1
    rfl
  have hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune (step nba c x)).slice.length),
        (idSlotMap (prune (step nba c x)).slice k).ω l = (j' : ℕ) ∧
        ((prune (step nba c x)).slice.get ⟨l, hl⟩).r < k := by
    intro j' hj'k
    refine ⟨j'.val, ?_, rfl, ?_⟩
    · omega
    · by_contra hge'
      have hlen : j'.val < (prune (step nba c x)).slice.length := by omega
      have h₁ : k ≤ ((prune (step nba c x)).slice.get ⟨j'.val, hlen⟩).r := by
        omega
      have h₂ := normalize_rank_ge_of_quiet
        (prune (step nba c x)).slice h_inj k j'.val hlen hquiet h₁
      have hget : (normalize (prune (step nba c x)).slice).length
          = (prune (step nba c x)).slice.length :=
        normalize_length (prune (step nba c x)).slice
      have h₂' : k ≤ ((normalize (prune (step nba c x)).slice).get
          ⟨j'.val, (by rw [hget]; exact hlen)⟩).r := h₂
      have h₃ : (c₁.rank j' : ℕ)
          = ((normalize (prune (step nba c x)).slice).get
              ⟨j'.val, (by rw [hget]; exact hlen)⟩).r := hc1_rank_ns j'
      omega
  have hslot_ω : u.val = (idSlotMap (prune (step nba c x)).slice k).ω
      (((step nba c x).take J).filter (·.s.Nonempty)).length :=
    hu_sigma.trans rfl
  have hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (idSlotMap (prune (step nba c x)).slice k).ω
        (((step nba c x).take (2*(j':ℕ)+1)).filter (·.s.Nonempty)).length :=
    fun j' _hjk' => (psi_sigma_of_lt_k nba c c₁ x k hdom ψ hψ_val j' _hjk').trans rfl
  have hu_lt_ψ : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      u.val < (ψ q).val :=
    fun q hpar hq_k =>
      (boundary_facts_of_survivor_slot nba c c₁ x k p u J hdom h_inj h_arity
        hc1_rank_ns ψ hψ_val hu_mem hu_sigma hJ hJne hJp₁ hJp₂ hu_raw_r
        q hpar hq_k).1
  have hmin_window : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      ∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ) :=
    fun q hpar hq_k =>
      (boundary_facts_of_survivor_slot nba c c₁ x k p u J hdom h_inj h_arity
        hc1_rank_ns ψ hψ_val hu_mem hu_sigma hJ hJne hJp₁ hJp₂ hu_raw_r
        q hpar hq_k).2
  exact gek_seam_profileLEk nba c c₁ x k p u J hdom h_inj
    (idSlotMap (prune (step nba c x)).slice k) hω_lt
    (normalize (prune (step nba c x)).slice) h_arity hc1_rank_ns hD_le
    ψ hψ_rank hψ_parent h_parent_stays hclassify hge hge₁ hle₁
    hpre_lt_k hslot_ω hψ_img hu_lt_ψ hmin_window hJ hJne hJp₁ hJp₂

/-- **The σ `< k` prelude (M4.4c δ-phase, the MergeSpec-level core).**  A slot
    of the merged-normalized slice with dense rank `< k` has a pruned position
    in its group whose pruned rank is `< k`: the group is nonempty
    (`grp_surj`), a `< k` member would be a C1 singleton forcing the group
    start's rank `< k`, so all members are `≥ k`, hence the merged value is
    `≥ k` (M1) and the dense rank is `≥ k` (S1 at the quiet-values fact) —
    contradiction.  This is the σ instantiation of the seam prelude
    `hpre_lt_k`. -/
lemma merged_prelude_of_lt_k {ps : PreSlice Q} {k K : ℕ} [Fintype Q]
    (σ : MergeSpec ps K) (hle : k ≤ K)
    (hquiet : ∀ v : ℕ, v < k → v ∈ ps.map (·.r))
    (c₁ : Component Q poolSize₁)
    (h_arity : c₁.arity = (normalize (mergeSlice ps σ)).length)
    (hc1_rank : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice ps σ)).get
        ⟨i'.val, (by rw [← h_arity]; exact i'.isLt)⟩).r)
    (j' : Fin c₁.arity) (hj'k : (c₁.rank j' : ℕ) < k) :
    ∃ (l : ℕ) (hl : l < ps.length), σ.grp ⟨l, hl⟩ = (j' : ℕ) ∧
      ((ps[l]'hl).r < k) := by
  -- j' ≤ grpMax, so grp_surj gives a position in j''s group
  have hj'le : (j':ℕ) ≤ σ.grpMax := by
    have h1 := j'.isLt
    have h2 := normalize_length (mergeSlice ps σ)
    have h3 := mergeSlice_length σ
    have h4 : c₁.arity = (normalize (mergeSlice ps σ)).length := h_arity
    omega
  obtain ⟨l, hl⟩ := σ.grp_surj (j':ℕ) hj'le
  refine ⟨l.val, l.isLt, hl, ?_⟩
  by_contra hge'
  have hge'k : k ≤ (ps[l.val]'l.isLt).r := by omega
  -- every member of the group has rank ≥ k: a <k member is a C1 singleton,
  -- forcing l (same group) to coincide with it
  have hmem : ∀ i : Fin ps.length, σ.grp i = σ.grp ⟨l.val, l.isLt⟩ →
      k ≤ (ps[i]'i.isLt).r := by
    intro i hi
    by_contra hlt
    have hlt' : (ps[i]'i.isLt).r < k := by omega
    have hsingle := σ.lt_k_single i (Nat.lt_of_lt_of_le hlt' hle)
      ⟨l.val, l.isLt⟩ (hi.symm)
    have hEq : (⟨l.val, l.isLt⟩ : Fin ps.length) = i := Fin.ext hsingle
    subst hEq
    have hlt2 : (ps[l.val]'l.isLt).r < k := hlt'
    omega
  have hM1 := mergedEntry_ge_of_members_ge σ
    ⟨σ.grp l, by
      have h1 := σ.grp_le_grpMax l
      omega⟩ k hmem
  have hS1 := merged_normalize_rank_ge_k σ hle hquiet
    ⟨σ.grp l, by
      have h1 := σ.grp_le_grpMax l
      omega⟩ hM1
  -- c₁.rank j' = the dense rank at grp l ≥ k — contradiction
  have hA : (j':ℕ) < (normalize (mergeSlice ps σ)).length := by
    rw [← h_arity]; exact j'.isLt
  have hG : σ.grp l < (normalize (mergeSlice ps σ)).length := by
    have h1 := σ.grp_le_grpMax l
    have h2 := normalize_length (mergeSlice ps σ)
    have h3 := mergeSlice_length σ
    omega
  have hFinEq : (⟨(j':ℕ), hA⟩ : Fin (normalize (mergeSlice ps σ)).length)
      = (⟨σ.grp l, hG⟩ : Fin (normalize (mergeSlice ps σ)).length) :=
    Fin.ext hl.symm
  have hden : (c₁.rank j' : ℕ)
      = ((normalize (mergeSlice ps σ)).get ⟨σ.grp l, hG⟩).r :=
    (hc1_rank j').trans (congrArg
      (fun x => ((normalize (mergeSlice ps σ)).get x : PreEntry Q).r) hFinEq)
  have hS1' : k ≤ ((normalize (mergeSlice ps σ)).get ⟨σ.grp l, hG⟩).r :=
    hS1
  omega

/-- **The σ boundary slot facts (M4.4c δ-phase, the σ glue for B2).**  For
    every parent `q` of `p` with rank `< k`, the surviving slot `u` (at the
    merged slot of the surviving pruned entry of the step entry at
    `J ∈ [2p, 2p+1]`, nonempty) sits strictly left of `ψ q` and is
    window-minimal: every slot in `(u, ψ q)` has rank `≥ c₁.rank u`.  The
    order step is the mono+C1 right-anchored strictness at the `< k`
    survivor anchor of RC(q); the minimality is the member-window floor (the
    (ε) step-window bound via `prune_slice_rank_ge_between_slots`) lifted by
    M1 and the dense-order mirror. -/
lemma boundary_facts_σ_of_survivor_slot {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (hc1_rank_nsσ : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_valσ : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (stepMergeSpec nba c x σs hne).grp
        ⟨(rc_survives_position nba c x k j' hdom hjk').choose,
         (rc_survives_position nba c x k j' hdom hjk').choose_spec.choose⟩)
    (hw_raw_r : ∀ (hcnt : (((step nba c x).take J).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcnt⟩).r
      ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2*(p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2*(p:ℕ)+1)
    (q : Fin c.arity) (hpar_p : c.parent p = some q)
    (hq_k : (c.rank q : ℕ) < k) :
    u.val < (ψ q).val ∧
    (∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ)) := by
  set ps := step nba c x with hps_def
  set pr := prune ps with hpr_def
  set σK := stepMergeSpec nba c x σs hne with hσK_def
  -- lengths
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hc1_arity : c₁.arity = (mergeSlice pr.slice σK).length :=
    h_arityσ.trans (normalize_length _)
  -- the counts
  have hq21 : 2*(q:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have h_p_lt_q : (p:ℕ) < (q:ℕ) := parent_right_of c hpar_p
  have hcnt_lt : ((ps.take J).filter (·.s.Nonempty)).length
      < ((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps J (2*(q:ℕ)+1) hJ hq21 (by omega) hJne
  -- the survivor position of ps[J] and its bound
  obtain ⟨w, hw_len, -, hw_cnt⟩ :=
    prune_slice_getElem_of_nonempty ps J hJ hJne
  have hwJlen : ((ps.take J).filter (·.s.Nonempty)).length
      < pr.slice.length := hw_cnt ▸ hw_len
  -- the RC(q) survivor anchor: the pruned entry at count(2q+1) has rank q
  obtain ⟨hcq, hcq_rank⟩ :=
    prune_survivor_rank_at_count nba c x k q hdom hq_k hq21
  have hanchor : ((prune ps).slice.get ⟨((ps.take (2*(q:ℕ)+1)).filter
      (·.s.Nonempty)).length, hcq⟩).r < k :=
    lt_of_eq_of_lt hcq_rank hq_k
  -- (ψ q).val = grp count(2q+1)  (choose-form → count-form)
  have hrcq_s : (ps[2*(q:ℕ)+1]'hq21).s = rightChild nba c q x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x q hq21)
  obtain ⟨ψq_idx, hψq_len, hψq_s, -⟩ :=
    rc_survives_position_exact nba c x k q hdom hq_k
  have hne_rcq : (ps[2*(q:ℕ)+1]'hq21).s.Nonempty := by
    rw [hrcq_s, ← hψq_s]
    exact prune_keeps_nonempty ps _ (List.get_mem _ _)
  have hψq_cnt : (ψ q).val = σK.grp
      ⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ := by
    have hψq := hψ_valσ q hq_k
    have hch := rc_survives_position nba c x k q hdom hq_k
    have hchoose_eq : hch.choose =
        ((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count ps (step_pairwise_disjoint nba c x)
        (2*(q:ℕ)+1) hq21 hne_rcq hch.choose hch.choose_spec.choose
        ((hch.choose_spec.choose_spec.1).trans hrcq_s.symm)
    have hFinEq : (⟨hch.choose, hch.choose_spec.choose⟩ : Fin pr.slice.length)
        = (⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩
            : Fin pr.slice.length) := Fin.ext hchoose_eq
    rw [hψq, hFinEq]
  -- the slot-map image equations (at the mergeSlotMapω level)
  have hωJ : mergeSlotMapω σK ((ps.take J).filter (·.s.Nonempty)).length
      = σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩ :=
    dif_pos hwJlen
  have hωq : mergeSlotMapω σK ((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length
      = σK.grp ⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ :=
    dif_pos hcq
  -- the anchor's rank bound in the C1-usable (getElem) form
  have hanchor2 : (pr.slice[((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length]'hcq).r
      < pr.domRank := by
    have h1 : (pr.slice.get
        ⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩).r < k :=
      hanchor
    have h3 : k ≤ pr.domRank := hdom
    simp only [List.get_eq_getElem] at h1 ⊢
    omega
  -- (δ) position order: u < ψ q (mono+C1 right-anchored strictness)
  have hnos : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
      < σK.grp ⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ := by
    have hmono := σK.mono ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
      ⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩
      (Nat.le_of_lt hcnt_lt)
    by_contra hge
    have heq : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
        = σK.grp ⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ :=
      Nat.le_antisymm hmono (Nat.not_lt.mp hge)
    have hsingle := σK.lt_k_single
      ⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ hanchor2
      ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩ heq
    have hsingle' : ((ps.take J).filter (·.s.Nonempty)).length
        = ((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length := hsingle
    omega
  have hu_lt : u.val < (ψ q).val := by
    rw [hslot_ω, hωJ, hψq_cnt]
    exact hnos
  refine ⟨hu_lt, ?_⟩
  -- (ζ) minimality via the member-window floor
  intro k' h1 h2
  -- k' ≤ grpMax, so it is some group's label
  have hk'le : (k':ℕ) ≤ σK.grpMax := by
    have h1' := k'.isLt
    have h2' := normalize_length (mergeSlice pr.slice σK)
    have h4 : c₁.arity = (normalize (mergeSlice pr.slice σK)).length := h_arityσ
    omega
  obtain ⟨m', hm'⟩ := σK.grp_surj (k':ℕ) hk'le
  -- the slot facts in grp form (the raw order fact kept for the dense mirror)
  have h1raw : (u:ℕ) < (k':ℕ) := h1
  rw [hslot_ω, hωJ] at h1
  rw [hψq_cnt, ← hm'] at h2
  -- m' ∈ (count J, count(2q+1)) by monotonicity
  have hm'_gt : ((ps.take J).filter (·.s.Nonempty)).length < m'.val := by
    by_contra hle'
    have hmono := σK.mono m' ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
      (Nat.le_of_not_lt hle')
    rw [hm'] at hmono
    omega
  have hm'_lt : m'.val < ((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length := by
    by_contra hge2
    have hmono := σK.mono
      ⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ m'
      (Nat.le_of_not_lt hge2)
    omega
  -- (ε) the step-window bound (pipeline-independent geometry)
  have hB_win : ∀ (j : ℕ), J < j → j < 2*(q:ℕ)+1 →
      ∀ hj : j < (step nba c x).length,
      (c.rank p : ℕ) ≤ ((step nba c x)[j]'hj).r := by
    intro j hj₁ hj₂ hj
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · have hr_arity : j / 2 < c.arity := by
        have h1 : j / 2 ≤ q := by omega
        exact Nat.lt_of_le_of_lt h1 q.isLt
      rw [step_getElem_rank_leftChild nba c x j hj hmod hr_arity]
      omega
    · have hr_arity : j / 2 < c.arity := by
        have h1 : j / 2 ≤ q := by omega
        exact Nat.lt_of_le_of_lt h1 q.isLt
      rw [step_getElem_rank_rightChild nba c x j hj hmod hr_arity]
      by_cases hkp : j / 2 = p
      · rw [show (⟨j / 2, hr_arity⟩ : Fin c.arity) = p from
          Fin.ext (by omega)]
      · have hpi := parent_interval c hpar_p
          (k := ⟨j / 2, hr_arity⟩) (by simp only []; omega)
          (by simp only []; omega)
        simpa using hpi
  -- every member of k''s group lies in the window, so has rank ≥ rank p
  have hmem : ∀ i : Fin pr.slice.length, σK.grp i = (k':ℕ) →
      (c.rank p : ℕ) ≤ (pr.slice[i]'i.isLt).r := by
    intro i hi
    have hi1 : ((ps.take J).filter (·.s.Nonempty)).length < i.val := by
      by_contra hle2
      have hmono := σK.mono i
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
        (Nat.le_of_not_lt hle2)
      rw [hi] at hmono
      omega
    have hi2 : i.val < ((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length := by
      by_contra hge3
      have hmono := σK.mono
        ⟨((ps.take (2*(q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ i
        (Nat.le_of_not_lt hge3)
      rw [hi] at hmono
      omega
    exact prune_slice_rank_ge_between_slots ps (step_pairwise_disjoint nba c x)
      (c.rank p : ℕ) J (2*(q:ℕ)+1) hJ hq21 (by omega) hne_rcq hB_win
      i.val i.isLt hi1 hi2
  have hk'bound : (k':ℕ) < σK.grpMax + 1 := by omega
  have hubound : u.val < σK.grpMax + 1 := by
    have h1 := u.isLt
    have h2 := hc1_arity
    omega
  have hM1 : (c.rank p : ℕ)
      ≤ (mergedEntry pr.slice σK ⟨k'.val, hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σK ⟨k'.val, hk'bound⟩ (c.rank p : ℕ) hmem
  -- the merged value at u's slot is ≤ the survivor's pruned rank ≤ rank p
  have hu_grp : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
      = u.val := hωJ.symm.trans hslot_ω.symm
  have hvu : (mergedEntry pr.slice σK ⟨u.val, hubound⟩).r
      ≤ (pr.slice.get
          ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩).r :=
    mergedEntry_rank_le_of_grp' σK
      ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩ ⟨u.val, hubound⟩
      hu_grp
  have hwr : (pr.slice.get ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩).r
      ≤ (c.rank p : ℕ) := hw_raw_r hwJlen
  -- the dense-order mirror at the merged slice
  have hv : (mergedEntry pr.slice σK ⟨u.val, hubound⟩).r
      ≤ (mergedEntry pr.slice σK ⟨k'.val, hk'bound⟩).r := by omega
  have hAuM : u.val < (mergeSlice pr.slice σK).length := by omega
  have hAk'M : (k':ℕ) < (mergeSlice pr.slice σK).length := by omega
  have hgeU : (mergeSlice pr.slice σK)[u.val]'hAuM
      = mergedEntry pr.slice σK ⟨u.val, hubound⟩ :=
    mergeSlice_getElem σK ⟨u.val, hubound⟩ hAuM
  have hgeK : (mergeSlice pr.slice σK)[(k':ℕ)]'hAk'M
      = mergedEntry pr.slice σK ⟨k'.val, hk'bound⟩ :=
    mergeSlice_getElem σK ⟨k'.val, hk'bound⟩ hAk'M
  have hv' : ((mergeSlice pr.slice σK)[u.val]'hAuM).r
      ≤ ((mergeSlice pr.slice σK)[(k':ℕ)]'hAk'M).r := by
    calc ((mergeSlice pr.slice σK)[u.val]'hAuM).r
        = (mergedEntry pr.slice σK ⟨u.val, hubound⟩).r := by rw [hgeU]
      _ ≤ (mergedEntry pr.slice σK ⟨k'.val, hk'bound⟩).r := hv
      _ = ((mergeSlice pr.slice σK)[(k':ℕ)]'hAk'M).r := by rw [hgeK]
  have hdense := normalize_dense_le_of_le u.val (k':ℕ)
    hAuM hAk'M (Nat.le_of_lt h1raw) hv'
  -- c₁.rank u = dense(u.val), c₁.rank k' = dense(k'.val)
  have hAu : u.val < (normalize (mergeSlice pr.slice σK)).length := by
    have hb := u.isLt
    have h2 := hc1_arity
    have h3 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hAk' : (k':ℕ) < (normalize (mergeSlice pr.slice σK)).length := by
    have hb := k'.isLt
    have h2 := hc1_arity
    have h3 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hru : (c₁.rank u : ℕ) = ((normalize (mergeSlice pr.slice σK)).get
      ⟨u.val, hAu⟩).r := hc1_rank_nsσ u
  have hrk' : (c₁.rank k' : ℕ) = ((normalize (mergeSlice pr.slice σK)).get
      ⟨(k':ℕ), hAk'⟩).r := hc1_rank_nsσ k'
  rw [hru, hrk']
  exact hdense


/-- **The σ adapter for the ≥k seam master (M4.4c δ-phase).**  The ω-form
    `gek_seam_profileLEk` instantiated with the merge slot map and the
    merged-normalized display slice: the σ-count identifications come from
    the choose-form `hψ_valσ` plus `prune_slice_slot_eq_filter_count`, the
    `< k` prelude from `merged_prelude_of_lt_k` (C1 + M1 + S1 at the
    quiet-values fact), and the per-parent boundary facts from
    `boundary_facts_σ_of_survivor_slot`.  This is the form
    `step_profile_monoσ` consumes. -/
lemma gek_seam_profileLEk_σ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (hc1_rank_nsσ : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_valσ : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (stepMergeSpec nba c x σs hne).grp
        ⟨(rc_survives_position nba c x k j' hdom hjk').choose,
         (rc_survives_position nba c x k j' hdom hjk').choose_spec.choose⟩)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hquietσ : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hw_raw_r : ∀ (hcnt : (((step nba c x).take J).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcnt⟩).r
      ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2*(p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2*(p:ℕ)+1) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  set ps := step nba c x with hps_def
  set pr := prune ps with hpr_def
  set σK := stepMergeSpec nba c x σs hne with hσK_def
  -- the display slice and its length chain (set-form atoms)
  have hAr : c₁.arity = (normalize (mergeSlice pr.slice σK)).length := h_arityσ
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hArM : c₁.arity = (mergeSlice pr.slice σK).length :=
    hAr.trans (normalize_length _)
  -- the merged ranks are pairwise distinct (for the dense-rank bridge)
  have hmg_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup σK h_inj)
  -- the dense-rank bound c₁.rank u ≤ c.rank p: u's slot is the σ(J) group,
  -- whose dense rank is ≤ its merged value ≤ the survivor's pruned rank
  have hcntJ : ((ps.take J).filter (·.s.Nonempty)).length < pr.slice.length := by
    obtain ⟨a, ha, -, hacnt⟩ := prune_slice_getElem_of_nonempty ps J hJ hJne
    rw [hacnt] at ha
    exact ha
  have hu_grp : u.val = σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length,
      hcntJ⟩ := by
    rw [hslot_ω]
    exact dif_pos hcntJ
  have hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ) := by
    have hGn : u.val < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := u.isLt
      omega
    have hGn' : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩
        < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := hGn
      rw [hu_grp] at h1
      exact h1
    have hGM : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩
        < (mergeSlice pr.slice σK).length := by
      have h1 := hGn'
      have h2 := normalize_length (mergeSlice pr.slice σK)
      omega
    have hGFin : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩
        < σK.grpMax + 1 := by
      have h1 := hmg_len
      omega
    have hFinEq : (⟨u.val, hGn⟩ : Fin (normalize (mergeSlice pr.slice σK)).length)
        = (⟨σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGn'⟩ :
            Fin (normalize (mergeSlice pr.slice σK)).length) := Fin.ext hu_grp
    have hget : ((normalize (mergeSlice pr.slice σK)).get ⟨u.val, hGn⟩ :
        PreEntry Q).r
        = ((normalize (mergeSlice pr.slice σK))[σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGn').r := by
      rw [congrArg (normalize (mergeSlice pr.slice σK)).get hFinEq,
        List.get_eq_getElem]
    have hdense : ((normalize (mergeSlice pr.slice σK))[σK.grp
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGn').r
        ≤ ((mergeSlice pr.slice σK)[σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGM).r :=
      normalize_dense_rank_le (mergeSlice pr.slice σK)
        (σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩) hGM hmg_inj
    have hgeM : ((mergeSlice pr.slice σK)[σK.grp
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGM).r
        = (mergedEntry pr.slice σK ⟨σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩).r :=
      congrArg (fun e => (e : PreEntry Q).r)
        (mergeSlice_getElem σK ⟨σK.grp ⟨((ps.take J).filter
          (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩ hGM)
    have hvv : (mergedEntry pr.slice σK ⟨σK.grp
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩).r
        ≤ (pr.slice.get
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩).r :=
      mergedEntry_rank_le_of_grp' σK
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩
        ⟨σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩ rfl
    have hwr : (pr.slice.get
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩).r
        ≤ (c.rank p : ℕ) := hw_raw_r hcntJ
    calc (c₁.rank u : ℕ)
        = ((normalize (mergeSlice pr.slice σK)).get ⟨u.val, hGn⟩).r :=
          hc1_rank_nsσ u
      _ = ((normalize (mergeSlice pr.slice σK))[σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGn').r := hget
      _ ≤ ((mergeSlice pr.slice σK)[σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGM).r := hdense
      _ = (mergedEntry pr.slice σK ⟨σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩).r := hgeM
      _ ≤ (pr.slice.get
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩).r := hvv
      _ ≤ (c.rank p : ℕ) := hwr
  -- the slot map and its ω-bound
  have hω_lt : ∀ m : ℕ, m < (prune (step nba c x)).slice.length →
      (mergeSlotMap σK hdom).ω m < c₁.arity := by
    intro m hm
    show mergeSlotMapω σK m < c₁.arity
    unfold mergeSlotMapω
    rw [dif_pos hm]
    have h1 := σK.grp_le_grpMax ⟨m, hm⟩
    omega
  -- the display-slice bridge pair
  have hD_le : ∀ (m : ℕ) (hm : m < (prune (step nba c x)).slice.length),
      ((normalize (mergeSlice pr.slice σK)).get
        ⟨(mergeSlotMap σK hdom).ω m, (by
          have h1 := hω_lt m hm
          have h2 : c₁.arity
              = (normalize (mergeSlice pr.slice σK)).length := hAr
          omega)⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r := by
    intro m hm
    have hωm : (mergeSlotMap σK hdom).ω m = σK.grp ⟨m, hm⟩ := by
      show mergeSlotMapω σK m = σK.grp ⟨m, hm⟩
      unfold mergeSlotMapω
      rw [dif_pos hm]
    have hGb : (mergeSlotMap σK hdom).ω m
        < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := hω_lt m hm
      have h2 : c₁.arity = (normalize (mergeSlice pr.slice σK)).length := hAr
      omega
    have hG : σK.grp ⟨m, hm⟩ < (mergeSlice pr.slice σK).length := by
      have h1 := σK.grp_le_grpMax ⟨m, hm⟩
      have h2 := hmg_len
      omega
    have hGn : σK.grp ⟨m, hm⟩ < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := normalize_length (mergeSlice pr.slice σK)
      omega
    have hGFin : σK.grp ⟨m, hm⟩ < σK.grpMax + 1 := by
      have h1 := hmg_len
      omega
    have hFinEq : (⟨(mergeSlotMap σK hdom).ω m, hGb⟩ :
        Fin (normalize (mergeSlice pr.slice σK)).length)
        = (⟨σK.grp ⟨m, hm⟩, hGn⟩ :
            Fin (normalize (mergeSlice pr.slice σK)).length) := Fin.ext hωm
    have hget : ((normalize (mergeSlice pr.slice σK)).get
        ⟨(mergeSlotMap σK hdom).ω m, hGb⟩ : PreEntry Q).r
        = ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨m, hm⟩]'hGn).r := by
      rw [congrArg (normalize (mergeSlice pr.slice σK)).get hFinEq,
        List.get_eq_getElem]
    have hdense : ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨m, hm⟩]'hGn).r
        ≤ ((mergeSlice pr.slice σK)[σK.grp ⟨m, hm⟩]'hG).r :=
      normalize_dense_rank_le (mergeSlice pr.slice σK) (σK.grp ⟨m, hm⟩) hG
        hmg_inj
    have hgeM : ((mergeSlice pr.slice σK)[σK.grp ⟨m, hm⟩]'hG).r
        = (mergedEntry pr.slice σK ⟨σK.grp ⟨m, hm⟩, hGFin⟩).r :=
      congrArg (fun e => (e : PreEntry Q).r)
        (mergeSlice_getElem σK ⟨σK.grp ⟨m, hm⟩, hGFin⟩ hG)
    have hvv : (mergedEntry pr.slice σK ⟨σK.grp ⟨m, hm⟩, hGFin⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r :=
      mergedEntry_rank_le_of_grp' σK ⟨m, hm⟩ ⟨σK.grp ⟨m, hm⟩, hGFin⟩ rfl
    exact le_of_eq_of_le hget (Nat.le_trans hdense (le_of_eq_of_le hgeM hvv))
  -- the σ prelude
  have hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune (step nba c x)).slice.length),
        (mergeSlotMap σK hdom).ω l = (j' : ℕ) ∧
        ((prune (step nba c x)).slice.get ⟨l, hl⟩).r < k := by
    intro j' hj'k
    obtain ⟨l, hl, hgrp, hrank⟩ :=
      merged_prelude_of_lt_k σK hdom hquietσ c₁ hAr hc1_rank_nsσ j' hj'k
    refine ⟨l, hl, ?_, ?_⟩
    · show mergeSlotMapω σK l = (j':ℕ)
      unfold mergeSlotMapω
      rw [dif_pos hl]
      exact hgrp
    · exact hrank
  -- the ψ-image identifications (choose-form → count-form → slot-map form)
  have hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (mergeSlotMap σK hdom).ω
        (((step nba c x).take (2*(j':ℕ)+1)).filter (·.s.Nonempty)).length := by
    intro j' _hjk'
    have hj21 : 2*(j':ℕ)+1 < (step nba c x).length := by
      rw [step_length nba c x]; omega
    have hrc_s : ((step nba c x)[2*(j':ℕ)+1]'hj21).s = rightChild nba c j' x :=
      congrArg PreEntry.s (step_entry_rightChild nba c x j' hj21)
    obtain ⟨idx, hidx, hs, -⟩ := rc_survives_position_exact nba c x k j' hdom _hjk'
    have hne : ((step nba c x)[2*(j':ℕ)+1]'hj21).s.Nonempty := by
      rw [hrc_s, ← hs]
      exact prune_keeps_nonempty (step nba c x) _ (List.get_mem _ _)
    have hch := rc_survives_position nba c x k j' hdom _hjk'
    have hchoose_eq : hch.choose =
        (((step nba c x).take (2*(j':ℕ)+1)).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count (step nba c x)
        (step_pairwise_disjoint nba c x) (2*(j':ℕ)+1) hj21 hne hch.choose
        hch.choose_spec.choose
        ((hch.choose_spec.choose_spec.1).trans hrc_s.symm)
    have hcntlen : (((step nba c x).take (2*(j':ℕ)+1)).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length := hchoose_eq ▸ hch.choose_spec.choose
    have hFinEq : (⟨hch.choose, hch.choose_spec.choose⟩ :
        Fin (prune (step nba c x)).slice.length)
        = (⟨(((step nba c x).take (2*(j':ℕ)+1)).filter (·.s.Nonempty)).length,
            hcntlen⟩ : Fin (prune (step nba c x)).slice.length) :=
      Fin.ext hchoose_eq
    show (ψ j').val = mergeSlotMapω σK _
    unfold mergeSlotMapω
    rw [hψ_valσ j' _hjk', hFinEq, dif_pos hcntlen]
  -- the per-parent boundary facts
  have hu_lt_ψ : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      u.val < (ψ q).val :=
    fun q hpar hq_k =>
      (boundary_facts_σ_of_survivor_slot nba c c₁ x k p u J hdom σs hne
        h_arityσ hc1_rank_nsσ ψ hψ_valσ hw_raw_r hslot_ω hJ hJne hJp₁ hJp₂
        q hpar hq_k).1
  have hmin_window : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      ∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ) :=
    fun q hpar hq_k =>
      (boundary_facts_σ_of_survivor_slot nba c c₁ x k p u J hdom σs hne
        h_arityσ hc1_rank_nsσ ψ hψ_valσ hw_raw_r hslot_ω hJ hJne hJp₁ hJp₂
        q hpar hq_k).2
  exact gek_seam_profileLEk nba c c₁ x k p u J hdom h_inj
    (mergeSlotMap σK hdom) hω_lt
    (normalize (mergeSlice pr.slice σK)) h_arityσ hc1_rank_nsσ hD_le
    ψ hψ_rank hψ_parent h_parent_stays hclassify hge hge₁ hle₁
    hpre_lt_k hslot_ω hψ_img hu_lt_ψ hmin_window hJ hJne hJp₁ hJp₂

/-- **The σ survivor-slot identification by set (the σ
    `psi_eq_survivor_slot`).**  A slot of the merged-normalized slice whose
    entry carries the rightChild set of a rank-`< k` position `p` IS the
    slot-map image of the RC(p) survivor position: the survivor's pruned rank
    is exactly `c.rank p < k`, so its group is a C1 singleton whose merged
    entry is the pruned entry itself (set exact), and the merged-normalized
    slice's entries are pairwise disjoint and nonempty. -/
lemma survivor_slot_eq_grp_of_rightChildσ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u : Fin c₁.arity)
    (hu_s : ((normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne)))[u.val]'
        (by rw [← h_arityσ]; exact u.isLt)).s = rightChild nba c p x) :
    u.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length := by
  set ps := step nba c x with hps_def
  set pr := prune ps with hpr_def
  set σK := stepMergeSpec nba c x σs hne with hσK_def
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hArM : c₁.arity = (mergeSlice pr.slice σK).length :=
    h_arityσ.trans (normalize_length _)
  -- the RC(p) step entry is nonempty (rank p < k ≤ domRank)
  have hp21 : 2*(p:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hrc_s : (ps[2*(p:ℕ)+1]'hp21).s = rightChild nba c p x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
  have hrj : (ps[2*(p:ℕ)+1]'hp21).r = (c.rank p : ℕ) :=
    congrArg PreEntry.r (step_entry_rightChild nba c x p hp21)
  have hmem_rc : (ps[2*(p:ℕ)+1]'hp21) ∈ ps := List.getElem_mem hp21
  have hne_rc : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
    have h := nonempty_of_rank_lt_domRank ps (ps[2*(p:ℕ)+1]'hp21) hmem_rc
      (by rw [hrj]; exact hp_rank.trans_le hdom)
    rw [hrc_s] at h ⊢
    exact h
  -- the survivor position of RC(p): its pruned entry carries the set and
  -- the exact rank
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k p hdom hp_rank
  have hpos : idx = ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps (step_pairwise_disjoint nba c x)
      (2*(p:ℕ)+1) hp21 hne_rc idx hidx (hs.trans hrc_s.symm)
  have hcnt_len : ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length
      < pr.slice.length := hpos ▸ hidx
  have hFinEq : (⟨idx, hidx⟩ : Fin pr.slice.length)
      = (⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt_len⟩ :
          Fin pr.slice.length) := Fin.ext hpos
  have hent : (pr.slice.get ⟨idx, hidx⟩ : PreEntry Q)
      = (pr.slice.get ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length,
          hcnt_len⟩) := by rw [hFinEq]
  have hset_cnt : (pr.slice.get
      ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt_len⟩).s
      = rightChild nba c p x := by rw [← hent]; exact hs
  have hrank_cnt : (pr.slice.get
      ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt_len⟩).r
      = (c.rank p : ℕ) := by rw [← hent]; exact hr
  -- the survivor's group is the C1 singleton at the count position
  have hltK : (pr.slice[(⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ : Fin pr.slice.length)]'hcnt_len).r < k := by
    have h1 : (pr.slice[(⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length,
        hcnt_len⟩ : Fin pr.slice.length)]'hcnt_len).r = (c.rank p : ℕ) := hrank_cnt
    omega
  have hc1 := mergedEntry_of_lt_k σK hdom
    ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt_len⟩ hltK
  -- the merged-normalized entry at the image slot carries the same set
  have hgrp : σK.grp ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ < (mergeSlice pr.slice σK).length := by
    have h1 := σK.grp_le_grpMax ⟨((ps.take (2*(p:ℕ)+1)).filter
      (·.s.Nonempty)).length, hcnt_len⟩
    omega
  have hGFin : σK.grp ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ < σK.grpMax + 1 := by
    have h1 := hmg_len
    omega
  have hs1 := normalize_get_s (mergeSlice pr.slice σK)
    (σK.grp ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt_len⟩)
    hgrp
  have hs2 : ((mergeSlice pr.slice σK)[σK.grp ⟨((ps.take (2*(p:ℕ)+1)).filter
      (·.s.Nonempty)).length, hcnt_len⟩]'hgrp).s
      = (mergedEntry pr.slice σK ⟨σK.grp ⟨((ps.take (2*(p:ℕ)+1)).filter
          (·.s.Nonempty)).length, hcnt_len⟩, hGFin⟩).s :=
    congrArg (fun e => (e : PreEntry Q).s)
      (mergeSlice_getElem σK ⟨σK.grp ⟨((ps.take (2*(p:ℕ)+1)).filter
        (·.s.Nonempty)).length, hcnt_len⟩, hGFin⟩ hgrp)
  have hgrpN : σK.grp ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ < (normalize (mergeSlice pr.slice σK)).length := by
    have h1 := hgrp
    have h2 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hset_img : ((normalize (mergeSlice pr.slice σK))[σK.grp
      ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt_len⟩]'hgrpN).s
      = rightChild nba c p x := by
    rw [hs1, hs2, hc1]
    exact hset_cnt
  -- position uniqueness on the merged-normalized slice
  have hmgn_pair : (normalize (mergeSlice pr.slice σK)).Pairwise
      (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
    normalize_preserves_pairwise_s _ (mergeSlice_pairwise_disjoint σK
      (prune_slice_pairwise_disjoint ps (step_pairwise_disjoint nba c x)))
  have hmgn_ne : ∀ (i : ℕ) (hi : i < (normalize (mergeSlice pr.slice σK)).length),
      ((normalize (mergeSlice pr.slice σK))[i]'hi).s.Nonempty := by
    intro i hi
    have hpr_ne : ∀ e ∈ pr.slice, e.s.Nonempty := prune_keeps_nonempty ps
    have hmg_ne := mergeSlice_keeps_nonempty σK hpr_ne
    have hnorm_ne := normalize_keeps_nonempty (mergeSlice pr.slice σK) hmg_ne
    exact hnorm_ne _ (List.getElem_mem hi)
  have hu_len : u.val < (normalize (mergeSlice pr.slice σK)).length := by
    have h1 := u.isLt
    have h2 : c₁.arity = (normalize (mergeSlice pr.slice σK)).length := h_arityσ
    omega
  have hinj := slice_set_injective (normalize (mergeSlice pr.slice σK))
    hmgn_pair hmgn_ne u.val
    (σK.grp ⟨((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt_len⟩)
    hu_len hgrpN (by rw [hu_s]; exact hset_img.symm)
  show u.val = mergeSlotMapω σK _
  unfold mergeSlotMapω
  rw [dif_pos hcnt_len]
  exact hinj

/-- **The σ right-child `< k` step (M4.4c C1', the σ mirror of
    `right_child_lt_k_step`).**  Rank `p < k` makes the RC(p) survivor's
    group a C1 singleton, so the slot carrying the rightChild set IS `ψ p`;
    the profile comparison is the cross-component chain. -/
lemma right_child_lt_k_stepσ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
        (((step nba c x).take (2*(j':ℕ)+1)).filter (·.s.Nonempty)).length)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u : Fin c₁.arity)
    (hu_s : ((normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne)))[u.val]'
        (by rw [← h_arityσ]; exact u.isLt)).s = rightChild nba c p x) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  have hu_grp := survivor_slot_eq_grp_of_rightChildσ nba c c₁ x k hdom σs hne
    h_arityσ p hp_rank u hu_s
  have hψp_val := hψ_img p hp_rank
  have hψp : ψ p = u := Fin.ext (by rw [hψp_val, hu_grp])
  rw [← hψp]
  exact cross_component_profileLEk_chain c c₁ ψ
    (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays k p hp_rank

/-- **The σ right-child `≥ k` step (M4.4c C2', the σ mirror of
    `right_child_ge_k_step`).**  The RC(p) survivor slot's step-entry sits at
    `2p+1` (nonempty); the survivor floor `k ≤ c₁.rank u` arrives as a
    hypothesis and the σ seam master finishes. -/
lemma right_child_ge_k_stepσ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (hc1_rank_nsσ : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_valσ : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (stepMergeSpec nba c x σs hne).grp
        ⟨(rc_survives_position nba c x k j' hdom hjk').choose,
         (rc_survives_position nba c x k j' hdom hjk').choose_spec.choose⟩)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hquietσ : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (p : Fin c.arity) (u : Fin c₁.arity)
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hp21 : 2*(p:ℕ)+1 < (step nba c x).length)
    (hJne : ((step nba c x)[2*(p:ℕ)+1]'hp21).s.Nonempty)
    (hw_raw_r : ∀ (hcnt : (((step nba c x).take (2*(p:ℕ)+1)).filter
        (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length,
          hcnt⟩).r ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  exact gek_seam_profileLEk_σ nba c c₁ x k p u (2*(p:ℕ)+1) hdom h_inj σs hne
    h_arityσ hc1_rank_nsσ ψ hψ_valσ hψ_rank hψ_parent h_parent_stays hclassify
    hquietσ hge hge₁ hw_raw_r hslot_ω hp21 hJne (by omega) (by omega)

/-- **The σ left-child `< k` step (M4.4c C3', the σ mirror of
    `left_child_lt_k_step`).**  Rank `p < k` makes RC(p) nonempty, so the
    LC(p) and RC(p) survivors sit at adjacent pruned positions `σ(2p)` and
    `σ(2p+1)`; the slot map keeps them adjacent (`noSkip`) and strictly
    ordered (mono+C1 at the RC anchor), hence equal slot values differ by
    exactly one and `c₁.parent u_lc = ψ p`.  The rank comparison
    `c₁.rank (ψ p) < c₁.rank u_lc` is value-based: the RC survivor's C1
    singleton has merged value exactly `rank p`, while every member of the
    LC group has rank `> rank p` (members other than the LC survivor have
    rank `≥ k` by C1; the LC survivor itself is fresh or consolidated-green),
    so M1 gives merged value `≥ rank p + 1` and the value-based dense-order
    strictness finishes. -/
lemma left_child_lt_k_stepσ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (hc1_rank_nsσ : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
        (((step nba c x).take (2*(j':ℕ)+1)).filter (·.s.Nonempty)).length)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u_lc : Fin c₁.arity)
    (h_lc_nonempty : (leftChild nba c p x).Nonempty)
    (hslot_lc : u_lc.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take (2*(p:ℕ))).filter (·.s.Nonempty)).length) :
    profileLEk k (rankProfile c₁ u_lc) (rankProfile c p) := by
  set ps := step nba c x
  set pr := prune ps
  set σK := stepMergeSpec nba c x σs hne
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hArM : c₁.arity = (mergeSlice pr.slice σK).length :=
    h_arityσ.trans (normalize_length _)
  have hmg_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup σK h_inj)
  -- the step entries at 2p / 2p+1
  have hp2 : 2*(p:ℕ) < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hp21 : 2*(p:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hlc_s : (ps[2*(p:ℕ)]'hp2).s = leftChild nba c p x :=
    congrArg PreEntry.s (step_entry_leftChild nba c x p hp2)
  have hrc_s : (ps[2*(p:ℕ)+1]'hp21).s = rightChild nba c p x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
  -- RC(p) is nonempty (rank p < k ≤ domRank)
  have h_rc_entry_nonempty : (rightChild nba c p x).Nonempty :=
    nonempty_of_rank_lt_domRank ps ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
      (rightChild_rank_is_original nba c p x)
      (by simp; exact hp_rank.trans_le hdom)
  have hne_rc : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
    rw [hrc_s]
    exact h_rc_entry_nonempty
  -- the survivor positions = the counts
  obtain ⟨aL, haL, haL_s, haL_cnt⟩ := prune_slice_getElem_of_nonempty ps
    (2*(p:ℕ)) hp2 (by rw [hlc_s]; exact h_lc_nonempty)
  obtain ⟨aR, haR, haR_s, haR_cnt⟩ := prune_slice_getElem_of_nonempty ps
    (2*(p:ℕ)+1) hp21 hne_rc
  have hset_L : ((prune ps).slice[aL]'haL).s = leftChild nba c p x :=
    haL_s.trans hlc_s
  have hset_R : ((prune ps).slice[aR]'haR).s = rightChild nba c p x :=
    haR_s.trans hrc_s
  -- position adjacency
  have hadj : aR = aL + 1 :=
    lc_rc_survivor_positions_adjacent nba c x p
      h_lc_nonempty h_rc_entry_nonempty aL aR haL haR hset_L hset_R
  -- the RC survivor's exact rank (the anchor for the order step)
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k p hdom hp_rank
  have hidx_eq_ar : idx = aR := prune_slice_set_injective ps
    (step_pairwise_disjoint nba c x) idx aR hidx haR
    (by
      have h1 : ((prune ps).slice[idx]'hidx).s = ((prune ps).slice[aR]'haR).s :=
        hs.trans hset_R.symm
      exact h1)
  have hFinEq : (⟨idx, hidx⟩ : Fin pr.slice.length) = ⟨aR, haR⟩ :=
    Fin.ext hidx_eq_ar
  have hgetR : (pr.slice.get ⟨idx, hidx⟩ : PreEntry Q).r = (pr.slice[aR]'haR).r := by
    rw [hFinEq, List.get_eq_getElem]
  have hr2 : (pr.slice.get ⟨idx, hidx⟩).r = (c.rank p : ℕ) := hr
  have hrank_R : (pr.slice[aR]'haR).r = (c.rank p : ℕ) := hgetR.symm.trans hr2
  -- the slot forms (the counts identified with the survivor positions)
  have hcJ : ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length
      < pr.slice.length := haL_cnt ▸ haL
  have hcR : ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length
      < pr.slice.length := haR_cnt ▸ haR
  have huJ : mergeSlotMapω σK ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length
      = σK.grp ⟨aL, haL⟩ :=
    (dif_pos hcJ).trans (congrArg σK.grp (Fin.ext haL_cnt.symm))
  have huR : mergeSlotMapω σK ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length
      = σK.grp ⟨aR, haR⟩ :=
    (dif_pos hcR).trans (congrArg σK.grp (Fin.ext haR_cnt.symm))
  have hulc_grp : u_lc.val = σK.grp ⟨aL, haL⟩ := hslot_lc.trans huJ
  have hurc_grp : (ψ p).val = σK.grp ⟨aR, haR⟩ := (hψ_img p hp_rank).trans huR
  -- u_lc < ψ p (mono + C1 at the anchor's rank p < k)
  have hanchor : (pr.slice[aR]'haR).r < k := by rw [hrank_R]; exact hp_rank
  have haLRa : (aL : ℕ) ≤ aR := by omega
  have hnos : σK.grp ⟨aL, haL⟩ < σK.grp ⟨aR, haR⟩ := by
    have hmono := σK.mono ⟨aL, haL⟩ ⟨aR, haR⟩ haLRa
    by_contra hge
    have heq : σK.grp ⟨aL, haL⟩ = σK.grp ⟨aR, haR⟩ :=
      Nat.le_antisymm hmono (Nat.not_lt.mp hge)
    have hsingle := σK.lt_k_single ⟨aR, haR⟩
      (by have h := hdom; omega : (pr.slice[aR]'haR).r < pr.domRank) ⟨aL, haL⟩ heq
    have hsingle' : (aL : ℕ) = aR := hsingle
    omega
  have hulc_urc : u_lc.val < (ψ p).val := by
    rw [hulc_grp, hurc_grp]
    exact hnos
  -- and the reverse at distance one (noSkip)
  have hbnd : aL + 1 < pr.slice.length := by omega
  have hstep : σK.grp ⟨aL + 1, hbnd⟩ ≤ σK.grp ⟨aL, haL⟩ + 1 :=
    σK.noSkip ⟨aL, haL⟩ hbnd
  have hFinEq2 : (⟨aL + 1, hbnd⟩ : Fin pr.slice.length) = ⟨aR, haR⟩ :=
    Fin.ext hadj.symm
  have hgrpEq : σK.grp ⟨aL + 1, hbnd⟩ = σK.grp ⟨aR, haR⟩ := congrArg σK.grp hFinEq2
  have hle : (ψ p).val ≤ u_lc.val + 1 := by
    rw [hurc_grp, hulc_grp]
    omega
  have hrc_eq : (ψ p).val = u_lc.val + 1 := by omega
  -- merged values: value(ψ p) = rank p (C1 singleton), value(u_lc) ≥ rank p + 1
  have hurcb : (ψ p).val < σK.grpMax + 1 := by
    have h1 := (ψ p).isLt
    have h2 := hArM
    omega
  have hubb : u_lc.val < σK.grpMax + 1 := by
    have h1 := u_lc.isLt
    have h2 := hArM
    omega
  have hme := mergedEntry_of_lt_k σK hdom ⟨aR, haR⟩ hanchor
  have hFinEq3 : (⟨(ψ p).val, hurcb⟩ : Fin (σK.grpMax + 1))
      = ⟨σK.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σK.grp_le_grpMax ⟨aR, haR⟩)⟩ :=
    Fin.ext hurc_grp
  have hval_R : (mergedEntry pr.slice σK ⟨(ψ p).val, hurcb⟩).r = (c.rank p : ℕ) := by
    calc (mergedEntry pr.slice σK ⟨(ψ p).val, hurcb⟩).r
        = (mergedEntry pr.slice σK ⟨σK.grp ⟨aR, haR⟩,
            Nat.lt_succ_of_le (σK.grp_le_grpMax ⟨aR, haR⟩)⟩).r :=
          congrArg (fun z => (mergedEntry pr.slice σK z : PreEntry Q).r) hFinEq3
      _ = (pr.slice[aR]'haR).r := by
        have h : (mergedEntry pr.slice σK ⟨σK.grp ⟨aR, haR⟩,
            Nat.lt_succ_of_le (σK.grp_le_grpMax ⟨aR, haR⟩)⟩).r
            = (pr.slice[aR]'haR).r :=
          congrArg (fun e => (e : PreEntry Q).r) hme
        exact h
      _ = (c.rank p : ℕ) := hrank_R
  -- every member of u_lc's group has rank > rank p
  have hmem : ∀ i : Fin pr.slice.length, σK.grp i = σK.grp ⟨aL, haL⟩ →
      (c.rank p : ℕ) + 1 ≤ (pr.slice[i]'i.isLt).r := by
    intro i hi
    by_cases heq : (i : ℕ) = aL
    · -- i = aL: the LC survivor — fresh (poolSize + p) or consolidated-green
      have hientry : (pr.slice[i]'i.isLt).r = (pr.slice[aL]'haL).r := by
        have hFe : (⟨aL, haL⟩ : Fin pr.slice.length) = i := Fin.ext heq.symm
        subst hFe
        rfl
      rw [hientry]
      by_cases hcons : (pr.slice[aL]'haL).r = poolSize + (p:ℕ)
      · have hsl : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
        omega
      · have hdomc : pr.domRank ≤ (pr.slice[aL]'haL).r :=
          consolidated_green_floor ps ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
            (leftChild_rank_is_fresh nba c p x) h_lc_nonempty
            (fun e' he' hs' => (congrArg PreEntry.r
              (pairwise_set_entry_eq ps (step_pairwise_disjoint nba c x)
                ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ e'
                (leftChild_rank_is_fresh nba c p x) he' h_lc_nonempty hs'.symm)).symm)
            (pr.slice[aL]'haL) (List.getElem_mem haL) hset_L hcons
        have h1 := hdom
        omega
    · -- i ≠ aL: rank < k would make i a C1 singleton → i = aL — contra
      by_cases hlt : (pr.slice[i]'i.isLt).r < k
      · have hsingle := σK.lt_k_single i (Nat.lt_of_lt_of_le hlt hdom) ⟨aL, haL⟩ hi.symm
        have heq' : aL = (i : ℕ) := hsingle
        omega
      · omega
  have hmem' : ∀ i : Fin pr.slice.length,
      σK.grp i = ((⟨u_lc.val, hubb⟩ : Fin (σK.grpMax + 1)) : ℕ) →
      (c.rank p : ℕ) + 1 ≤ (pr.slice[i]'i.isLt).r := by
    intro i hi
    exact hmem i (hi.trans hulc_grp)
  have hM1 : (c.rank p : ℕ) + 1
      ≤ (mergedEntry pr.slice σK ⟨u_lc.val, hubb⟩).r :=
    mergedEntry_ge_of_members_ge σK ⟨u_lc.val, hubb⟩ ((c.rank p : ℕ) + 1) hmem'
  -- the merged-value order, then the dense-order strictness between the two
  have hval_lt : (mergedEntry pr.slice σK ⟨(ψ p).val, hurcb⟩).r
      < (mergedEntry pr.slice σK ⟨u_lc.val, hubb⟩).r := by
    rw [hval_R]
    omega
  have hurc_nlen : (ψ p).val < (normalize (mergeSlice pr.slice σK)).length := by
    have h1 := hurcb
    have h2 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hulc_nlen : u_lc.val < (normalize (mergeSlice pr.slice σK)).length := by
    have h1 := hubb
    have h2 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hurc_mlen : (ψ p).val < (mergeSlice pr.slice σK).length := by omega
  have hulc_mlen : u_lc.val < (mergeSlice pr.slice σK).length := by omega
  have h1mg : ((mergeSlice pr.slice σK)[(ψ p).val]'hurc_mlen).r
      = (mergedEntry pr.slice σK ⟨(ψ p).val, hurcb⟩).r :=
    congrArg (fun e => (e : PreEntry Q).r)
      (mergeSlice_getElem σK ⟨(ψ p).val, hurcb⟩ hurc_mlen)
  have h2mg : ((mergeSlice pr.slice σK)[u_lc.val]'hulc_mlen).r
      = (mergedEntry pr.slice σK ⟨u_lc.val, hubb⟩).r :=
    congrArg (fun e => (e : PreEntry Q).r)
      (mergeSlice_getElem σK ⟨u_lc.val, hubb⟩ hulc_mlen)
  have hmg_lt : ((mergeSlice pr.slice σK)[(ψ p).val]'hurc_mlen).r
      < ((mergeSlice pr.slice σK)[u_lc.val]'hulc_mlen).r := by
    rw [h1mg, h2mg]
    exact hval_lt
  have hdense_cmp : ((normalize (mergeSlice pr.slice σK))[(ψ p).val]'hurc_nlen).r
      < ((normalize (mergeSlice pr.slice σK))[u_lc.val]'hulc_nlen).r :=
    (normalize_rank_lt_iff (mergeSlice pr.slice σK) (ψ p).val u_lc.val
      hurc_mlen hulc_mlen hmg_inj).mp hmg_lt
  -- the c₁-rank compare
  have hurc_r : (c₁.rank (ψ p) : ℕ)
      = ((normalize (mergeSlice pr.slice σK))[(ψ p).val]'hurc_nlen).r := by
    have h := hc1_rank_nsσ (ψ p)
    rw [List.get_eq_getElem] at h
    exact h
  have hulc_r : (c₁.rank u_lc : ℕ)
      = ((normalize (mergeSlice pr.slice σK))[u_lc.val]'hulc_nlen).r := by
    have h := hc1_rank_nsσ u_lc
    rw [List.get_eq_getElem] at h
    exact h
  have hcmp : (c₁.rank (ψ p) : ℕ) < (c₁.rank u_lc : ℕ) := by
    rw [hurc_r, hulc_r]
    exact hdense_cmp
  -- parent + assemble
  have hmin : ∀ k' : Fin c₁.arity, (u_lc:ℕ) < (k':ℕ) → (k':ℕ) < (ψ p).val →
      (c₁.rank u_lc : ℕ) ≤ (c₁.rank k' : ℕ) := fun k' h1 h2 => by omega
  have h_par_eq : c₁.parent u_lc = some (ψ p) :=
    parent_eq_some c₁ hulc_urc hcmp hmin
  have h_rp_eq : rankProfile c₁ u_lc =
      rankProfile c₁ (ψ p) ++ [(c₁.rank u_lc : ℕ)] :=
    rankProfile_cons_parent c₁ h_par_eq
  have h_app : profileLEk k (rankProfile c₁ (ψ p) ++ [(c₁.rank u_lc : ℕ)])
      (rankProfile c₁ (ψ p)) := by
    rcases Nat.lt_or_ge (c₁.rank u_lc : ℕ) k with hlt_lc | hge_lc
    · exact profileLEk_append_lt hlt_lc
    · exact profileLEk_append_ge hge_lc
  have h_chain : profileLEk k (rankProfile c₁ (ψ p)) (rankProfile c p) :=
    cross_component_profileLEk_chain c c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays k p hp_rank
  rw [h_rp_eq]
  exact profileLEk_trans k h_app h_chain

/-- **The σ left-child `≥ k` step (M4.4c C4-σ).**  If RC(p) is nonempty, the
    LC survivor's merged slot sits left of the RC survivor's (grp-monotonicity
    at the survivor counts), so within-component monotonicity gives
    `rp u_lc ⊴ rp u_rc` and the σ right-child `≥ k` step at the RC survivor's
    merged slot `u_rc` finishes.  If RC(p) is empty, the LC survivor absorbs
    the empty RC(p) entry (its pruned rank is then `≤ rank p` while the
    fresh/green dichotomy keeps it `≥ k`), so the floor lives at `u_lc`
    directly and the σ seam master applies at `J = 2p`.  The ρ-coupling
    `q ∈ c₁.sets u_lc` and the slot identification `hslot_lc` stay
    caller-side. -/
lemma left_child_ge_k_stepσ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠
        ((prune (step nba c x)).slice[b]'hb).r)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (hc1_rank_nsσ : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r)
    (hc1_setsσ : ∀ i' : Fin c₁.arity, c₁.sets i' =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne)))[i'.val]'
          (by rw [← h_arityσ]; exact i'.isLt)).s)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_valσ : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (stepMergeSpec nba c x σs hne).grp
        ⟨(rc_survives_position nba c x k j' hdom hjk').choose,
         (rc_survives_position nba c x k j' hdom hjk').choose_spec.choose⟩)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hquietσ : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (p : Fin c.arity) (u_lc : Fin c₁.arity)
    (q : Q) (hq_lc : q ∈ c₁.sets u_lc)
    (h_lc_nonempty : (leftChild nba c p x).Nonempty)
    (hslot_lc : u_lc.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take (2*(p:ℕ))).filter (·.s.Nonempty)).length)
    (hge : k ≤ (c.rank p : ℕ)) :
    profileLEk k (rankProfile c₁ u_lc) (rankProfile c p) := by
  set ps := step nba c x
  set pr := prune ps
  set σK := stepMergeSpec nba c x σs hne
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hArM : c₁.arity = (mergeSlice pr.slice σK).length :=
    h_arityσ.trans (normalize_length _)
  have hdisj_ps := step_pairwise_disjoint nba c x
  have hp2 : 2*(p:ℕ) < ps.length := by
    rw [step_length nba c x]; omega
  have hp21 : 2*(p:ℕ)+1 < ps.length := by
    rw [step_length nba c x]; omega
  have h_ps_2p : (ps[2*(p:ℕ)]'hp2)
      = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ :=
    step_entry_leftChild nba c x p hp2
  have h_ps_2p1 : (ps[2*(p:ℕ)+1]'hp21)
      = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ :=
    step_entry_rightChild nba c x p hp21
  have hlc_s : (ps[2*(p:ℕ)]'hp2).s = leftChild nba c p x := by
    rw [h_ps_2p]
  have hrc_s : (ps[2*(p:ℕ)+1]'hp21).s = rightChild nba c p x := by
    rw [h_ps_2p1]
  have hne_lc2 : (ps[2*(p:ℕ)]'hp2).s.Nonempty := by
    rw [hlc_s]; exact h_lc_nonempty
  -- the LC survivor position aL and the slot form of u_lc
  obtain ⟨aL, haL, haL_s, haL_cnt⟩ := prune_slice_getElem_of_nonempty ps
    (2*(p:ℕ)) hp2 hne_lc2
  have hset_L : ((prune ps).slice[aL]'haL).s = leftChild nba c p x :=
    haL_s.trans hlc_s
  have hcJ : ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length
      < pr.slice.length := haL_cnt ▸ haL
  have huJ : mergeSlotMapω σK ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length
      = σK.grp ⟨aL, haL⟩ :=
    (dif_pos hcJ).trans (congrArg σK.grp (Fin.ext haL_cnt.symm))
  have hulc_grp : u_lc.val = σK.grp ⟨aL, haL⟩ := hslot_lc.trans huJ
  by_cases hrc_ne : (rightChild nba c p x).Nonempty
  · -- RC(p) nonempty: monotone rp u_lc ⊴ rp u_rc + the σ right-child ≥k step
    have hne_rc : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
      rw [hrc_s]; exact hrc_ne
    obtain ⟨aR, haR, haR_s, haR_cnt⟩ := prune_slice_getElem_of_nonempty ps
      (2*(p:ℕ)+1) hp21 hne_rc
    have hset_R : ((prune ps).slice[aR]'haR).s = rightChild nba c p x :=
      haR_s.trans hrc_s
    have hadj : aR = aL + 1 :=
      lc_rc_survivor_positions_adjacent nba c x p
        h_lc_nonempty hrc_ne aL aR haL haR hset_L hset_R
    -- the RC survivor entry's rank ≤ rank p
    obtain ⟨e_rc, h_rc_surv_mem, h_rc_surv_s, h_rc_surv_le⟩ :=
      nonempty_entry_survives_prune_rank_le ps
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
        (rightChild_rank_is_original nba c p x) hrc_ne
    obtain ⟨wR, hwR_mem, hwR_eq⟩ := List.mem_iff_getElem.mp h_rc_surv_mem
    have hwR_s : (pr.slice[wR]'hwR_mem).s = rightChild nba c p x := by
      rw [hwR_eq, h_rc_surv_s]
    have hwR_eq' : wR = aR := prune_slice_set_injective ps
      hdisj_ps wR aR hwR_mem haR (hwR_s.trans hset_R.symm)
    have hwR_eq'' : aR = wR := hwR_eq'.symm
    subst hwR_eq''
    have hpr_le : (pr.slice[aR]'haR).r ≤ (c.rank p : ℕ) := by
      calc (pr.slice[aR]'haR).r = e_rc.r :=
            congrArg (fun e => (e : PreEntry Q).r) hwR_eq
        _ ≤ (c.rank p : ℕ) := h_rc_surv_le
    -- the rank-uniqueness for the green-floor dichotomy
    have h_inj_rc : ∀ e' ∈ ps, e'.s = rightChild nba c p x →
        e'.r = (c.rank p : ℕ) := by
      intro e' he' hs'
      have h : ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ = e' :=
        pairwise_set_entry_eq ps hdisj_ps
          ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ e'
          (rightChild_rank_is_original nba c p x) he' hrc_ne hs'.symm
      exact (congrArg (fun e => (e : PreEntry Q).r) h).symm
    -- the ≥k floor at the pruned RC survivor
    have hpr_ge_k : k ≤ (pr.slice[aR]'haR).r := by
      by_cases hcons : (pr.slice[aR]'haR).r = (c.rank p : ℕ)
      · have h := hge
        omega
      · have hdomc : pr.domRank ≤ (pr.slice[aR]'haR).r :=
          consolidated_green_floor ps ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
            (rightChild_rank_is_original nba c p x) hrc_ne h_inj_rc
            (pr.slice[aR]'haR) (List.getElem_mem haR) hset_R hcons
        have h := hdom
        omega
    -- u_rc := ⟨grp aR⟩: bounds + the floor bridge
    have hu_rc_bnd : σK.grp ⟨aR, haR⟩ < c₁.arity := by
      have h1 := σK.grp_le_grpMax ⟨aR, haR⟩
      have h2 := hArM
      have h3 := hmg_len
      omega
    have hGFinR : σK.grp ⟨aR, haR⟩ < σK.grpMax + 1 := by
      have h1 := σK.grp_le_grpMax ⟨aR, haR⟩
      omega
    have hGrn : σK.grp ⟨aR, haR⟩ < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := σK.grp_le_grpMax ⟨aR, haR⟩
      have h2 := hmg_len
      have h3 := normalize_length (mergeSlice pr.slice σK)
      omega
    have hGrm : σK.grp ⟨aR, haR⟩ < (mergeSlice pr.slice σK).length := by
      have h1 := σK.grp_le_grpMax ⟨aR, haR⟩
      have h2 := hmg_len
      omega
    have hge₁_rc : k ≤ (c₁.rank (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) : ℕ) := by
      have h1 := hc1_rank_nsσ (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)
      rw [h1]
      exact merged_normalize_rank_ge_k_of_group_ge σK hdom hquietσ aR haR
        hpr_ge_k hGFinR
    -- the slot form of u_rc at the RC count
    have hcR : ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length
        < pr.slice.length := haR_cnt ▸ haR
    have huRω : mergeSlotMapω σK ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length
        = σK.grp ⟨aR, haR⟩ :=
      (dif_pos hcR).trans (congrArg σK.grp (Fin.ext haR_cnt.symm))
    have hslot_rc : (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity).val
        = mergeSlotMapω (stepMergeSpec nba c x σs hne)
          (((step nba c x).take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length :=
      huRω.symm
    -- the surviving rank bound at the RC count (count-form)
    have hw_raw_r_rc : ∀ (hcnt : (((step nba c x).take (2*(p:ℕ)+1)).filter
        (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
        ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length,
            hcnt⟩).r ≤ (c.rank p : ℕ) := by
      intro hcnt
      have hFe : (⟨(((step nba c x).take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length,
          hcnt⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aR, haR⟩ :=
        Fin.ext haR_cnt.symm
      have hget : ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt⟩
          : PreEntry Q).r = ((prune ps).slice[aR]'haR).r := by
        rw [congrArg (prune (step nba c x)).slice.get hFe, List.get_eq_getElem]
      rw [hget]
      exact hpr_le
    -- the ρ-coupling at U_rc
    obtain ⟨q_rc, hq_rc⟩ := id hrc_ne
    have hq_rc_pr : q_rc ∈ ((prune ps).slice[aR]'haR).s := by
      rw [hset_R]; exact hq_rc
    have hq_rc_mg : q_rc ∈ (mergedEntry pr.slice σK ⟨σK.grp ⟨aR, haR⟩, hGFinR⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aR, haR⟩, rfl, hq_rc_pr⟩
    have hme : ((mergeSlice pr.slice σK)[σK.grp ⟨aR, haR⟩]'hGrm)
        = mergedEntry pr.slice σK ⟨σK.grp ⟨aR, haR⟩, hGFinR⟩ :=
      mergeSlice_getElem σK ⟨σK.grp ⟨aR, haR⟩, hGFinR⟩ hGrm
    have hnorm : ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨aR, haR⟩]'hGrn).s
        = ((mergeSlice pr.slice σK)[σK.grp ⟨aR, haR⟩]'hGrm).s :=
      normalize_get_s (mergeSlice pr.slice σK) (σK.grp ⟨aR, haR⟩) hGrm
    have hq_rc_mgns : q_rc ∈
        ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨aR, haR⟩]'hGrn).s := by
      rw [hnorm]
      rw [hme]
      exact hq_rc_mg
    have hsets_rc : q_rc ∈ c₁.sets (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) := by
      rw [hc1_setsσ (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)]
      show q_rc ∈ ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨aR, haR⟩]'hGrn).s
      exact hq_rc_mgns
    -- monotone: rp u_lc ⊴ rp u_rc
    have h_qt_lc : q ∈ c₁.Q_t := by
      rw [Component.Q_t, Set.mem_iUnion]; exact ⟨u_lc, hq_lc⟩
    have h_qt_rc : q_rc ∈ c₁.Q_t := by
      rw [Component.Q_t, Set.mem_iUnion]
      exact ⟨(⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity), hsets_rc⟩
    have h_rp_lc : rankProfileOf c₁ q h_qt_lc = rankProfile c₁ u_lc :=
      rankProfileOf_eq_of_mem c₁ q h_qt_lc u_lc hq_lc
    have h_rp_rc : rankProfileOf c₁ q_rc h_qt_rc
        = rankProfile c₁ (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) :=
      rankProfileOf_eq_of_mem c₁ q_rc h_qt_rc
        (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) hsets_rc
    have hmono_step := profile_monotone c₁ k h_qt_rc h_qt_lc
      (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) hsets_rc
      u_lc hq_lc
      (by show (u_lc:ℕ) ≤ (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)
          have h1 := hulc_grp
          have h2 := σK.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (by have h3 := hadj; omega : (aL:ℕ) ≤ aR)
          show (u_lc:ℕ) ≤ σK.grp ⟨aR, haR⟩
          rw [hulc_grp]
          exact h2)
    rw [h_rp_lc, h_rp_rc] at hmono_step
    -- the σ right-child ≥k step at u_rc
    have h_gek_rc := right_child_ge_k_stepσ nba c c₁ x k hdom h_inj σs hne
      h_arityσ hc1_rank_nsσ ψ hψ_valσ hψ_rank hψ_parent h_parent_stays
      hclassify hquietσ p (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)
      hge hge₁_rc hp21 hne_rc hw_raw_r_rc hslot_rc
    exact profileLEk_trans k hmono_step h_gek_rc
  · -- RC(p) empty: the LC survivor absorbs the empty RC(p) entry; the σ seam
    -- master applies to u_lc directly at J = 2p.
    have he_empty : ¬ (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
      rw [h_ps_2p1]; exact hrc_ne
    obtain ⟨e', he'mem, he's, he'r⟩ :=
      prune_absorb_empty_rank_le ps (2*(p:ℕ)) (2*(p:ℕ)+1)
        ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
        (h_ps_2p ▸ List.getElem?_eq_getElem hp2)
        (h_ps_2p1 ▸ List.getElem?_eq_getElem hp21)
        (by omega)
        (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
        (by rw [← h_ps_2p]; exact hne_lc2)
        (by rw [← h_ps_2p1]; exact he_empty)
    obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
    have hws : ((prune ps).slice[w']'hw).s = leftChild nba c p x := by
      rw [hw_eq, he's]
    have hww : w' = aL := prune_slice_set_injective ps
      hdisj_ps w' aL hw haL (hws.trans hset_L.symm)
    have hF : (⟨aL, haL⟩ : Fin ((prune ps).slice.length)) = ⟨w', hw⟩ :=
      Fin.ext hww.symm
    have hw_eq' : ((prune ps).slice[aL]'haL) = e' := by
      rw [← hw_eq]
      exact congrArg ((prune ps).slice.get) hF
    have hpr_le_l : (pr.slice[aL]'haL).r ≤ (c.rank p : ℕ) := by
      calc (pr.slice[aL]'haL).r = e'.r :=
            congrArg (fun e => (e : PreEntry Q).r) hw_eq'
        _ ≤ (c.rank p : ℕ) := he'r
    -- the ≥k floor at the pruned LC survivor (fresh/green dichotomy)
    have h_inj_lc : ∀ e' ∈ ps, e'.s = leftChild nba c p x →
        e'.r = poolSize + (p : ℕ) := by
      intro e' he' hs'
      have h : ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ = e' :=
        pairwise_set_entry_eq ps hdisj_ps
          ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ e'
          (leftChild_rank_is_fresh nba c p x) he' h_lc_nonempty hs'.symm
      exact (congrArg (fun e => (e : PreEntry Q).r) h).symm
    have hpr_ge_k_l : k ≤ (pr.slice[aL]'haL).r := by
      by_cases hcons : (pr.slice[aL]'haL).r = poolSize + (p : ℕ)
      · have hlt : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
        have h := hge
        omega
      · have hdomc : pr.domRank ≤ (pr.slice[aL]'haL).r :=
          consolidated_green_floor ps ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
            (leftChild_rank_is_fresh nba c p x) h_lc_nonempty h_inj_lc
            (pr.slice[aL]'haL) (List.getElem_mem haL) hset_L hcons
        have h := hdom
        omega
    -- the floor bridge to c₁
    have hGFinL : σK.grp ⟨aL, haL⟩ < σK.grpMax + 1 := by
      have h1 := σK.grp_le_grpMax ⟨aL, haL⟩
      omega
    have hge₁_lc : k ≤ (c₁.rank u_lc : ℕ) := by
      have h1 := hc1_rank_nsσ u_lc
      rw [h1]
      -- goal: k ≤ ((normalize mg).get ⟨u_lc.val, by-block⟩).r
      -- u_lc.val = σK.grp ⟨aL, haL⟩ (propositional) — Fin.ext transport
      have hnLC : u_lc.val < (normalize (mergeSlice pr.slice σK)).length := by
        have h1 : u_lc.val < c₁.arity := u_lc.isLt
        have h2 := hArM
        have h3 := normalize_length (mergeSlice pr.slice σK)
        omega
      have hnLG : σK.grp ⟨aL, haL⟩ < (normalize (mergeSlice pr.slice σK)).length := by
        have h1 := σK.grp_le_grpMax ⟨aL, haL⟩; have h2 := hmg_len
        have h3 := normalize_length (mergeSlice pr.slice σK); omega
      have hFe : (⟨u_lc.val, hnLC⟩ : Fin (normalize (mergeSlice pr.slice σK)).length)
          = ⟨σK.grp ⟨aL, haL⟩, hnLG⟩ := Fin.ext hulc_grp
      have hget : ((normalize (mergeSlice pr.slice σK)).get ⟨u_lc.val, hnLC⟩ : PreEntry Q).r
          = ((normalize (mergeSlice pr.slice σK)).get ⟨σK.grp ⟨aL, haL⟩, hnLG⟩ : PreEntry Q).r :=
        congrArg (fun i => ((normalize (mergeSlice pr.slice σK)).get i : PreEntry Q).r) hFe
      -- connect the goal's get (proof by-block) to hget's get (hnLC) — defeq
      rw [show ((normalize (mergeSlice pr.slice σK)).get
          ⟨u_lc.val, (by rw [← h_arityσ]; exact u_lc.isLt)⟩ : PreEntry Q).r
          = ((normalize (mergeSlice pr.slice σK)).get ⟨u_lc.val, hnLC⟩ : PreEntry Q).r from rfl]
      rw [hget, List.get_eq_getElem]
      exact merged_normalize_rank_ge_k_of_group_ge σK hdom hquietσ aL haL
        hpr_ge_k_l hGFinL
    -- the count-form bound at u_lc's count and the σ seam master at J = 2p
    have hw_raw_r_lc : ∀ (hcnt : (((step nba c x).take (2*(p:ℕ))).filter
        (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
        ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2*(p:ℕ))).filter (·.s.Nonempty)).length,
            hcnt⟩).r ≤ (c.rank p : ℕ) := by
      intro hcnt
      have hFe : (⟨(((step nba c x).take (2*(p:ℕ))).filter (·.s.Nonempty)).length,
          hcnt⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aL, haL⟩ :=
        Fin.ext haL_cnt.symm
      have hget : ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2*(p:ℕ))).filter (·.s.Nonempty)).length, hcnt⟩
          : PreEntry Q).r = ((prune ps).slice[aL]'haL).r := by
        rw [congrArg (prune (step nba c x)).slice.get hFe, List.get_eq_getElem]
      rw [hget]
      exact hpr_le_l
    exact gek_seam_profileLEk_σ nba c c₁ x k p u_lc (2*(p:ℕ)) hdom h_inj σs hne
      h_arityσ hc1_rank_nsσ ψ hψ_valσ hψ_rank hψ_parent h_parent_stays
      hclassify hquietσ hge hge₁_lc hw_raw_r_lc hslot_lc hp2 hne_lc2
      (by omega) (by omega)

/-- **ψ p is the survivor slot of the RC(p) entry (M4.4c, was two inline
    set-uniqueness dances in `step_profile_mono`'s RC- and LC-<k cases).**
    Both `ψ p` (the `rc_survives_position` choose) and the surviving slot
    `u_raw` carry the rightChild set; pairwise disjointness of the step slice
    forces the pruned position to be unique. -/
lemma psi_eq_survivor_slot {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_val : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (rc_survives_position nba c x k j' hdom hjk').choose)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u_raw : ℕ) (hu₁ : u_raw < c₁.arity)
    (hu_mem : u_raw < (prune (step nba c x)).slice.length)
    (hu_s : ((prune (step nba c x)).slice[u_raw]'hu_mem).s = rightChild nba c p x) :
    ψ p = ⟨u_raw, hu₁⟩ := by
  have h_surv := rc_survives_position nba c x k p hdom hp_rank
  have h_choose_pr : h_surv.choose < (prune (step nba c x)).slice.length :=
    h_surv.choose_spec.choose
  have h_choose_s : ((prune (step nba c x)).slice.get
      ⟨h_surv.choose, h_choose_pr⟩).s = rightChild nba c p x :=
    h_surv.choose_spec.choose_spec.1
  have h_same := prune_slice_set_injective (step nba c x)
    (step_pairwise_disjoint nba c x)
    h_surv.choose u_raw h_choose_pr hu_mem (h_choose_s.trans hu_s.symm)
  exact Fin.ext ((hψ_val p hp_rank).trans h_same)

/-- **The survivor floor lifted to the dense rank (M4.4c C-phase, was three
    inline floor dances in `step_profile_mono`'s LC/RC ≥k branches).**  A
    step entry `e₀` with nonempty set and rank ≥ k whose survivor slot is
    `u` has `k ≤ c₁.rank u` — `prune_survivor_rank_ge` gives the normalized
    rank, the rank bridge lifts it to the component rank. -/
lemma survivor_floor_dense {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_arity : c₁.arity = (normalize (prune (step nba c x)).slice).length)
    (hc1_rank_ns : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (prune (step nba c x)).slice).get
        ⟨i'.val, (by rw [← h_arity]; exact i'.isLt)⟩).r)
    (hquiet : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (e₀ : PreEntry Q) (he₀_mem : e₀ ∈ step nba c x) (hne₀ : e₀.s.Nonempty)
    (hge₀ : k ≤ e₀.r)
    (u : Fin c₁.arity)
    (hu_mem : u.val < (prune (step nba c x)).slice.length)
    (hu_s : ((prune (step nba c x)).slice[u.val]'hu_mem).s = e₀.s) :
    k ≤ (c₁.rank u : ℕ) := by
  have h_ns := prune_survivor_rank_ge nba c x k hdom hquiet e₀ he₀_mem hne₀ hge₀
    u.val hu_mem hu_s
  rw [hc1_rank_ns u]
  have h := h_ns
  simp only [List.get_eq_getElem] at h ⊢
  exact h

/-- **The survivor slot carries the entry's set (M4.4c C-phase, was the inline
    sets-identification dance in `step_profile_mono`'s LC/RC openings).**  The
    sets-to-normalized-slice bridge arrives as a hypothesis (for the
    `macroTransitionMS` components it is `rfl`). -/
lemma survivor_slot_sets {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol)
    (e₀ : PreEntry Q)
    (u : Fin c₁.arity)
    (hu_mem : u.val < (prune (step nba c x)).slice.length)
    (hu_s : ((prune (step nba c x)).slice[u.val]'hu_mem).s = e₀.s)
    (h_arity : c₁.arity = (normalize (prune (step nba c x)).slice).length)
    (hc1_sets : ∀ i' : Fin c₁.arity, c₁.sets i' =
      ((normalize (prune (step nba c x)).slice)[i'.val]'
        (by rw [← h_arity]; exact i'.isLt)).s) :
    c₁.sets u = e₀.s := by
  rw [hc1_sets u, normalize_get_s (prune (step nba c x)).slice u.val hu_mem]
  exact hu_s

/-- **The right-child <k step (M4.4c C1', was the ANC case of `step_profile_mono`'s
    right-child branch).**  The RC(p) survivor slot IS `ψ p` (set uniqueness), so
    the cross-component chain gives `profileLEk k (rp c₁ u) (rp c p)`. -/
lemma right_child_lt_k_step {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_val : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (rc_survives_position nba c x k j' hdom hjk').choose)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u : Fin c₁.arity)
    (hu_mem : u.val < (prune (step nba c x)).slice.length)
    (hu_s : ((prune (step nba c x)).slice[u.val]'hu_mem).s = rightChild nba c p x) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  have hψp : ψ p = u :=
    psi_eq_survivor_slot nba c c₁ x k hdom ψ hψ_val p hp_rank u.val u.isLt
      hu_mem hu_s
  rw [← hψp]
  exact cross_component_profileLEk_chain c c₁ ψ
    (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays k p hp_rank

/-- **The right-child ≥k step (M4.4c C2', was the ≥k seam case of
    `step_profile_mono`'s right-child branch).**  The RC(p) survivor slot's
    step-entry sits at `2p+1` (nonempty), its σ-id and survivor floor are
    derived here, and the ≥k seam master finishes. -/
lemma right_child_ge_k_step {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity)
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
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hquiet : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (h_rc_mem : ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ ∈ step nba c x)
    (h_rc_nonempty : (rightChild nba c p x).Nonempty)
    (hge : k ≤ (c.rank p : ℕ))
    (hu_mem : u.val < (prune (step nba c x)).slice.length)
    (hu_s : ((prune (step nba c x)).slice[u.val]'hu_mem).s = rightChild nba c p x)
    (hu_r : ((prune (step nba c x)).slice[u.val]'hu_mem).r ≤ (c.rank p : ℕ)) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  have hp21 : 2*(p:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hrc_s : ((step nba c x)[2*(p:ℕ)+1]'hp21).s = rightChild nba c p x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
  have hJne : ((step nba c x)[2*(p:ℕ)+1]'hp21).s.Nonempty := by
    rw [hrc_s]; exact h_rc_nonempty
  have hu_sigma : u.val =
      (((step nba c x).take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count (step nba c x)
      (step_pairwise_disjoint nba c x)
      (2*(p:ℕ)+1) hp21 hJne u.val hu_mem (hu_s.trans hrc_s.symm)
  have hge₁ := survivor_floor_dense nba c c₁ x k hdom h_arity hc1_rank_ns hquiet
    ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ h_rc_mem h_rc_nonempty hge
    u hu_mem hu_s
  exact gek_seam_profileLEk_id nba c c₁ x k p u (2*(p:ℕ)+1) hdom h_inj h_arity
    hc1_rank_ns ψ hψ_val hψ_rank hψ_parent h_parent_stays
    hclassify hquiet hge hge₁ hu_mem hu_sigma hp21 hJne (by omega) (by omega) hu_r

/-- **The left-child <k step (M4.4c C1, was the ~110-line rank-<k case of
    `step_profile_mono`'s left-child branch).**  Rank p < k makes RC(p)
    nonempty, so L(p) and R(p) are ADJACENT survivors with R(p) < L(p) in
    rank; hence `c₁.parent u_lc = u_rc` and
    `rp c₁ u_lc = rp c₁ u_rc ++ [c₁.rank u_lc]` — the appended element keeps
    (≥ k) or lengthens (< k) the cut, and the ANC chain at `ψ p = u_rc`
    finishes.  Room-free: the fresh/consolidated split needs no room
    hypothesis. -/
lemma left_child_lt_k_step {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity)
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
    (hp_rank : (c.rank p : ℕ) < k)
    (u_lc : Fin c₁.arity)
    (hu_lc_mem : u_lc.val < (prune (step nba c x)).slice.length)
    (hu_lc_s : ((prune (step nba c x)).slice[u_lc.val]'hu_lc_mem).s
      = leftChild nba c p x)
    (h_lc_nonempty : (leftChild nba c p x).Nonempty) :
    profileLEk k (rankProfile c₁ u_lc) (rankProfile c p) := by
  let ps := step nba c x
  let pr := prune ps
  have hdisj_ps := step_pairwise_disjoint nba c x
  -- RC(p) is nonempty (rank p < k ≤ domRank) and its survivor is u_rc.
  have h_rc_entry_nonempty : (rightChild nba c p x).Nonempty :=
    nonempty_of_rank_lt_domRank ps
      ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
      (rightChild_rank_is_original nba c p x)
      (by simp; exact hp_rank.trans_le hdom)
  have h_lc_mem : ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ ∈ ps :=
    leftChild_rank_is_fresh nba c p x
  obtain ⟨e_rc, h_rc_surv_mem, h_rc_surv_s, h_rc_surv_le⟩ :=
    nonempty_entry_survives_prune_rank_le ps
      ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
      (rightChild_rank_is_original nba c p x) h_rc_entry_nonempty
  obtain ⟨u_rc_raw, hu_rc_mem, hu_rc_eq⟩ := List.mem_iff_getElem.mp h_rc_surv_mem
  have hu_rc_s : (pr.slice[u_rc_raw]'hu_rc_mem).s = rightChild nba c p x := by
    rw [hu_rc_eq, h_rc_surv_s]
  have hu_rc_fin : u_rc_raw < c₁.arity := by
    rw [h_arity, normalize_length]; exact hu_rc_mem
  -- ψ p = u_rc (set uniqueness; both positions carry the rightChild set)
  have h_ψ_to_u_rc : ψ p = ⟨u_rc_raw, hu_rc_fin⟩ :=
    psi_eq_survivor_slot nba c c₁ x k hdom ψ hψ_val p hp_rank u_rc_raw hu_rc_fin
      hu_rc_mem hu_rc_s
  -- The ANC chain: rp c₁ (ψ p) ≤ rp c p
  have h_chain : profileLEk k (rankProfile c₁ (ψ p)) (rankProfile c p) :=
    cross_component_profileLEk_chain c c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays
      k p hp_rank
  -- Adjacency: u_rc_raw = u_lc.val + 1 (L(p) at ps-index 2p, R(p) at 2p+1)
  have hp2 : 2*(p:ℕ) < ps.length := by rw [step_length nba c x]; omega
  have hp21 : 2*(p:ℕ)+1 < ps.length := by rw [step_length nba c x]; omega
  have h_positions : u_rc_raw = u_lc.val + 1 :=
    lc_rc_survivor_positions_adjacent nba c x p
      h_lc_nonempty h_rc_entry_nonempty u_lc.val u_rc_raw
      hu_lc_mem hu_rc_mem hu_lc_s hu_rc_s
  let u_rc : Fin c₁.arity := ⟨u_rc_raw, hu_rc_fin⟩
  -- Rank comparison in pr.slice: pr[u_rc].r = c.rank p (exact, via
  -- rc_survives_position_exact + set uniqueness)
  have h_pr_rc_r : (pr.slice[u_rc_raw]'hu_rc_mem).r = (c.rank p : ℕ) := by
    obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
      rc_survives_position_exact nba c x k p hdom hp_rank
    have hinj2 := prune_slice_set_injective ps hdisj_ps
    have h_idx_eq : idx = u_rc_raw :=
      hinj2 idx u_rc_raw hidx hu_rc_mem (hidx_s.trans hu_rc_s.symm)
    subst h_idx_eq
    exact hidx_r
  -- Rank comparison, room-free: if the LC survivor kept its fresh rank,
  -- rank p < poolSize ≤ fresh; if it was consolidated down, its rank is
  -- green → ≥ domRank ≥ k > rank p (hp_rank).  No room hypothesis.
  have h_pr_cmp : (pr.slice[u_rc_raw]'hu_rc_mem).r <
      (pr.slice[u_lc.val]'hu_lc_mem).r := by
    rw [h_pr_rc_r]
    by_cases hcons : (pr.slice[u_lc.val]'hu_lc_mem).r = poolSize + (p : ℕ)
    · rw [hcons]
      have : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
      omega
    · have hdomc : (prune (step nba c x)).domRank
          ≤ (pr.slice[u_lc.val]'hu_lc_mem).r :=
        consolidated_green_floor ps
        ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ h_lc_mem h_lc_nonempty
        (fun e' he' hs' => (congrArg PreEntry.r
          (pairwise_set_entry_eq ps hdisj_ps
            ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ e' h_lc_mem he'
            h_lc_nonempty hs'.symm)).symm)
        (pr.slice[u_lc.val]'hu_lc_mem) (List.getElem_mem hu_lc_mem) hu_lc_s hcons
      omega
  -- ns rank comparison (order isomorphism)
  have h_ns_cmp : ((normalize pr.slice)[u_rc_raw]'
      (by rw [normalize_length]; exact hu_rc_mem)).r <
      ((normalize pr.slice)[u_lc.val]'
        (by rw [normalize_length]; exact hu_lc_mem)).r :=
    (normalize_rank_lt_iff pr.slice u_rc_raw u_lc.val hu_rc_mem hu_lc_mem
      h_inj).mp h_pr_cmp
  -- comp rank comparison (the rank bridge)
  have h_comp_rc_r : (c₁.rank u_rc : ℕ) =
      ((normalize pr.slice)[u_rc_raw]'
        (by rw [normalize_length]; exact hu_rc_mem)).r := by
    have h := hc1_rank_ns u_rc
    convert h using 2; rfl
  have h_comp_lc_r : (c₁.rank u_lc : ℕ) =
      ((normalize pr.slice)[u_lc.val]'
        (by rw [normalize_length]; exact hu_lc_mem)).r := by
    have h := hc1_rank_ns u_lc
    convert h using 2; rfl
  have h_comp_cmp : c₁.rank u_rc < c₁.rank u_lc := by
    rw [Fin.lt_def, h_comp_rc_r, h_comp_lc_r]; exact h_ns_cmp
  -- Minimality is trivial: no position strictly between u_lc and u_lc+1
  have hmin : ∀ (k' : Fin c₁.arity), (u_lc:ℕ) < k' → (k':ℕ) < u_rc →
      c₁.rank u_lc ≤ c₁.rank k' := by
    intro k' h1 h2
    have h1' : u_lc.val < (k':ℕ) := h1
    have h2' : (k':ℕ) < u_rc_raw := h2
    have : (k':ℕ) = u_lc.val + 1 := by omega
    omega
  -- parent u_lc = u_rc
  have h_par_eq : c₁.parent u_lc = some u_rc :=
    parent_eq_some c₁ (by show u_lc.val < u_rc_raw; omega) h_comp_cmp hmin
  -- rp u_lc = rp u_rc ++ [rank u_lc]
  have h_rp_eq : rankProfile c₁ u_lc =
      rankProfile c₁ u_rc ++ [(c₁.rank u_lc : ℕ)] :=
    rankProfile_cons_parent c₁ h_par_eq
  -- The appended element: ≥ k keeps the cut (append_ge); < k lengthens
  -- it (the visit case, append_lt) — no floor hypothesis needed.
  have h_app : profileLEk k (rankProfile c₁ u_rc ++ [(c₁.rank u_lc : ℕ)])
      (rankProfile c₁ u_rc) := by
    rcases Nat.lt_or_ge (c₁.rank u_lc : ℕ) k with hlt_lc | hge_lc
    · exact profileLEk_append_lt hlt_lc
    · exact profileLEk_append_ge hge_lc
  rw [h_ψ_to_u_rc] at h_chain
  rw [h_rp_eq]
  exact profileLEk_trans k h_app h_chain

/-- **The left-child ≥k step (M4.4c C2, was the ~130-line rank-≥k case of
    `step_profile_mono`'s left-child branch).**  If RC(p) is nonempty, `u_lc`
    sits just left of the RC(p) survivor `u_rc`, so within-component
    monotonicity gives `rp u_lc ⊴ rp u_rc` and the right-child ≥k step at
    `u_rc` finishes.  If RC(p) is empty, the LC survivor absorbs the empty
    RC(p) entry (rank p), so `pr[u_lc].r ≤ rank p` and the ≥k seam master
    applies to `u_lc` directly at `J = 2p`. -/
lemma left_child_ge_k_step {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u_lc : Fin c₁.arity)
    (q : Q) (hq_lc : q ∈ c₁.sets u_lc)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (h_arity : c₁.arity = (normalize (prune (step nba c x)).slice).length)
    (hc1_rank_ns : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (prune (step nba c x)).slice).get
        ⟨i'.val, (by rw [← h_arity]; exact i'.isLt)⟩).r)
    (hc1_sets : ∀ i' : Fin c₁.arity, c₁.sets i' =
      ((normalize (prune (step nba c x)).slice)[i'.val]'
        (by rw [← h_arity]; exact i'.isLt)).s)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_val : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (rc_survives_position nba c x k j' hdom hjk').choose)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q' : Fin c.arity, c.parent j = some q' → (c.rank q' : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hquiet : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (h_lc_nonempty : (leftChild nba c p x).Nonempty)
    (hu_lc_mem : u_lc.val < (prune (step nba c x)).slice.length)
    (hu_lc_s : ((prune (step nba c x)).slice[u_lc.val]'hu_lc_mem).s
      = leftChild nba c p x)
    (hge : k ≤ (c.rank p : ℕ)) :
    profileLEk k (rankProfile c₁ u_lc) (rankProfile c p) := by
  let ps := step nba c x
  let pr := prune ps
  have hdisj_ps := step_pairwise_disjoint nba c x
  have h_lc_mem : ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ ∈ ps :=
    leftChild_rank_is_fresh nba c p x
  have hp2 : 2*(p:ℕ) < ps.length := by rw [step_length nba c x]; omega
  have hp21 : 2*(p:ℕ)+1 < ps.length := by rw [step_length nba c x]; omega
  have h_ps_2p : (ps[2*(p:ℕ)]'hp2)
      = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ :=
    step_entry_leftChild nba c x p hp2
  have h_ps_2p1 : (ps[2*(p:ℕ)+1]'hp21)
      = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ :=
    step_entry_rightChild nba c x p hp21
  have hl_s : (ps[2*(p:ℕ)]'hp2).s = leftChild nba c p x := by
    rw [h_ps_2p]
  have h_lc_ps_nonempty : (ps[2*(p:ℕ)]'hp2).s.Nonempty := by
    rw [h_ps_2p]; exact h_lc_nonempty
  have h_lc_σ : u_lc.val = ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj_ps (2*(p:ℕ)) hp2 h_lc_ps_nonempty
      u_lc.val hu_lc_mem (hu_lc_s.trans hl_s.symm)
  by_cases hrc_ne : (rightChild nba c p x).Nonempty
  · -- RC(p) nonempty: rp u_lc ⊴ rp u_rc (within-component monotonicity)
    -- and the right-child ≥k step at the RC(p) survivor u_rc.
    have h_rc_ps_nonempty : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
      rw [h_ps_2p1]; exact hrc_ne
    have hrc_s : (ps[2*(p:ℕ)+1]'hp21).s = rightChild nba c p x :=
      congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
    obtain ⟨e_rc, h_rc_surv_mem, h_rc_surv_s, h_rc_surv_le⟩ :=
      nonempty_entry_survives_prune_rank_le ps
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
        (rightChild_rank_is_original nba c p x) hrc_ne
    obtain ⟨u_rc_raw, hu_rc_mem, hu_rc_eq⟩ := List.mem_iff_getElem.mp h_rc_surv_mem
    have hu_rc_s : (pr.slice[u_rc_raw]'hu_rc_mem).s
        = rightChild nba c p x := by
      rw [hu_rc_eq, h_rc_surv_s]
    have hu_rc_fin : u_rc_raw < c₁.arity := by
      rw [h_arity, normalize_length]; exact hu_rc_mem
    have hu_rc_r : (pr.slice[u_rc_raw]'hu_rc_mem).r ≤ (c.rank p : ℕ) := by
      rw [hu_rc_eq]; exact h_rc_surv_le
    -- adjacency: u_rc_raw = u_lc.val + 1 (L(p) at 2p, R(p) at 2p+1)
    have h_adj : u_rc_raw = u_lc.val + 1 :=
      lc_rc_survivor_positions_adjacent nba c x p
        h_lc_nonempty hrc_ne u_lc.val u_rc_raw hu_lc_mem hu_rc_mem
        hu_lc_s hu_rc_s
    -- within-component monotonicity: rp u_lc ⊴ rp u_rc
    have h_qt_lc : q ∈ c₁.Q_t := by
      rw [Component.Q_t, Set.mem_iUnion]; exact ⟨u_lc, hq_lc⟩
    obtain ⟨q_rc, hq_rc⟩ := id hrc_ne
    have h_sets_rc : c₁.sets (⟨u_rc_raw, hu_rc_fin⟩ : Fin c₁.arity)
        = rightChild nba c p x :=
      survivor_slot_sets nba c c₁ x
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
        (⟨u_rc_raw, hu_rc_fin⟩ : Fin c₁.arity) hu_rc_mem hu_rc_s
        h_arity hc1_sets
    have h_qt_rc : q_rc ∈ c₁.Q_t := by
      rw [Component.Q_t, Set.mem_iUnion]
      exact ⟨⟨u_rc_raw, hu_rc_fin⟩, by rw [h_sets_rc]; exact hq_rc⟩
    have h_mono := profile_monotone c₁ k h_qt_rc h_qt_lc
      (⟨u_rc_raw, hu_rc_fin⟩ : Fin c₁.arity)
      (by rw [h_sets_rc]; exact hq_rc)
      u_lc hq_lc (by show u_lc.val ≤ u_rc_raw; omega)
    have h_rp_lc : rankProfileOf c₁ q h_qt_lc = rankProfile c₁ u_lc :=
      rankProfileOf_eq_of_mem c₁ q h_qt_lc u_lc hq_lc
    have h_rp_rc : rankProfileOf c₁ q_rc h_qt_rc
        = rankProfile c₁ (⟨u_rc_raw, hu_rc_fin⟩ : Fin c₁.arity) :=
      rankProfileOf_eq_of_mem c₁ q_rc h_qt_rc (⟨u_rc_raw, hu_rc_fin⟩ :
        Fin c₁.arity) (by rw [h_sets_rc]; exact hq_rc)
    rw [h_rp_lc, h_rp_rc] at h_mono
    have h_gek_rc := right_child_ge_k_step nba c c₁ x k p
      (⟨u_rc_raw, hu_rc_fin⟩ : Fin c₁.arity) hdom h_inj h_arity hc1_rank_ns
      ψ hψ_val hψ_rank hψ_parent h_parent_stays hclassify
      hquiet (rightChild_rank_is_original nba c p x) hrc_ne hge
      hu_rc_mem hu_rc_s hu_rc_r
    exact profileLEk_trans k h_mono h_gek_rc
  · -- RC(p) empty: the LC survivor absorbs the empty RC(p) entry
    -- (rank p), so pr[u_lc].r ≤ rank p and the ≥k lemma applies to
    -- u_lc directly at J = 2p.
    have he_empty : ¬ (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
      rw [h_ps_2p1]; exact hrc_ne
    obtain ⟨e', he'mem, he's, he'r⟩ :=
      prune_absorb_empty_rank_le ps (2*(p:ℕ)) (2*(p:ℕ)+1)
        ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
        (h_ps_2p ▸ List.getElem?_eq_getElem hp2)
        (h_ps_2p1 ▸ List.getElem?_eq_getElem hp21)
        (by omega)
        (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
        (by rw [← h_ps_2p]; exact h_lc_ps_nonempty)
        (by rw [← h_ps_2p1]; exact he_empty)
    obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
    have hws : ((prune ps).slice[w']'hw).s = leftChild nba c p x := by
      rw [hw_eq, he's]
    have hww : w' = u_lc.val :=
      prune_slice_set_injective ps hdisj_ps w' u_lc.val hw hu_lc_mem
        (hws.trans hu_lc_s.symm)
    have hw_eq' : ((prune ps).slice[u_lc.val]'hu_lc_mem) = e' := by
      subst hww
      exact hw_eq
    have hpr_ulc_le : (pr.slice[u_lc.val]'hu_lc_mem).r ≤ (c.rank p : ℕ) := by
      calc (pr.slice[u_lc.val]'hu_lc_mem).r = e'.r := by rw [hw_eq']
        _ ≤ (c.rank p : ℕ) := he'r
    -- The LC survivor absorbed the empty RC(p) entry; the LC entry's
    -- original rank poolSize + p is ≥ k (rank p < poolSize), so the
    -- hardened survivor floor gives the dense rank directly.
    have hge₁_lc := survivor_floor_dense nba c c₁ x k hdom h_arity hc1_rank_ns
      hquiet
      ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ h_lc_mem h_lc_nonempty
      (by have hlt : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
          show k ≤ poolSize + (p : ℕ)
          omega)
      u_lc hu_lc_mem hu_lc_s
    exact gek_seam_profileLEk_id nba c c₁ x k p u_lc (2*(p:ℕ)) hdom h_inj h_arity
      hc1_rank_ns ψ hψ_val hψ_rank hψ_parent h_parent_stays
      hclassify hquiet hge hge₁_lc hu_lc_mem h_lc_σ hp2 h_lc_ps_nonempty
      (by omega) (by omega) hpr_ulc_le

end LeanNbadet.Determinize.Soundness
