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

end LeanNbadet.Determinize.Soundness
