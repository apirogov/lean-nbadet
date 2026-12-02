/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Soundness.KNeverRedPieces

/-!
# Soundness step 4: `k` is never red (det:1518–1532)

## Contents
- The factorization shorthands `kresStep` / `kresSlice` / `kresSpec` /
  `kresMerged` / `kresNorm` (binder-size plumbing for the extraction).
- `k_never_red_res`, `k_never_red_tail`, `k_never_red_case2`,
  `k_never_redσ_lt_pool` and the assembly `k_never_redσ`.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- Factorized step slice (keeps binder types small). -/
private noncomputable abbrev kresStep (nba : NA.Buchi Q Symbol) [Fintype Q] (σs : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) (i : ℕ) : PreSlice Q :=
  (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))
private noncomputable abbrev kresSlice (nba : NA.Buchi Q Symbol) [Fintype Q] (σs : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) (i : ℕ) : PreSlice Q :=
  (prune (kresStep nba σs ms0 w htrans i)).slice
private noncomputable abbrev kresSpec (nba : NA.Buchi Q Symbol) [Fintype Q] (σs : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) (i : ℕ)
    (hne : 0 < (kresSlice nba σs ms0 w htrans i).length) :=
  stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne
private noncomputable abbrev kresMerged (nba : NA.Buchi Q Symbol) [Fintype Q] (σs : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) (i : ℕ)
    (hne : 0 < (kresSlice nba σs ms0 w htrans i).length) : PreSlice Q :=
  mergeSlice (kresSlice nba σs ms0 w htrans i) (kresSpec nba σs ms0 w htrans i hne)
private noncomputable abbrev kresNorm (nba : NA.Buchi Q Symbol) [Fintype Q] (σs : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) (i : ℕ)
    (hne : 0 < (kresSlice nba σs ms0 w htrans i).length) : PreSlice Q :=
  normalize (kresMerged nba σs ms0 w htrans i hne)

/-- **The `B < j_z` order fact of `k_never_red_res` (extracted):** the
    rank-profile prefixes of `B` and `j_z` force the root-side index to be
    larger. -/
private lemma k_never_red_res_jz_gt_B (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i i₀ : ℕ) (hi : i ≥ i₀)
    (h_step3_4 : ∀ i ≥ i₀, k ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i))
    (pos_i B j_z : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (hB_rank : ↑((macroStateSeqσ nba σs ms0 w htrans i).comp.rank B) =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i))
    (h_at' : profileAtσ nba σs w haccept ms0 hinit htrans i =
      rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i)
    (h_mi_prof : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) ∈
      profileAtσ nba σs w haccept ms0 hinit htrans i)
    (hjz_prof : ↑((macroStateSeqσ nba σs ms0 w htrans i).comp.rank j_z) ∈
      rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i)
    (hjz_lt_k : (macroStateSeqσ nba σs ms0 w htrans i).comp.rank j_z < k) :
    (B : ℕ) < (j_z : ℕ) := by
  obtain ⟨restB, hrestB⟩ := rankProfile_prefix_of_mem
    (macroStateSeqσ nba σs ms0 w htrans i).comp (i := pos_i) (u := B)
    (by rw [hB_rank, ← h_at']; exact h_mi_prof)
  obtain ⟨restz, hrestz⟩ := rankProfile_prefix_of_mem
    (macroStateSeqσ nba σs ms0 w htrans i).comp (i := pos_i) (u := j_z)
    hjz_prof
  have hlastB := rankProfile_last (macroStateSeqσ nba σs ms0 w htrans i).comp B
  have hlastz := rankProfile_last (macroStateSeqσ nba σs ms0 w htrans i).comp j_z
  rcases Nat.le_total (rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp B).length
    (rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp j_z).length
    with hlen | hlen
  · exfalso
    have h1 : (rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp j_z
        ++ restz).take (rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp B).length
        = rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp B := by
      rw [← hrestz, hrestB, List.take_append_of_le_length (Nat.le_refl _),
        List.take_length]
    have hpfx : rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp B
        <+: rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp j_z := by
      rw [← h1, List.take_append_of_le_length hlen]
      exact List.take_prefix _ _
    obtain ⟨t', ht'⟩ := hpfx
    have hmemB : ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank B : ℕ)
        ∈ rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp B :=
      List.mem_of_getLast? hlastB
    have hmemB' : ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank B : ℕ)
        ∈ rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp j_z := by
      rw [← ht']; exact List.mem_append_left _ hmemB
    have hmemB'' : ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank B : ℕ)
        ∈ walkUp (macroStateSeqσ nba σs ms0 w htrans i).comp
          (macroStateSeqσ nba σs ms0 w htrans i).comp.arity j_z := by
      simp only [rankProfile, List.mem_reverse] at hmemB'
      exact hmemB'
    have hle := walkUp_rank_le_head (macroStateSeqσ nba σs ms0 w htrans i).comp
      (macroStateSeqσ nba σs ms0 w htrans i).comp.arity j_z _ hmemB''
    rw [hB_rank] at hle
    have h1 := hjz_lt_k
    have h2 := h_step3_4 i hi
    omega
  · -- rp j_z is a prefix of rp B: j_z is on B's chain, hence B ≤ j_z
    have h1 : (rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp B
        ++ restB).take (rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp j_z).length
        = rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp j_z := by
      rw [← hrestB, hrestz, List.take_append_of_le_length (Nat.le_refl _),
        List.take_length]
    have hpfx : rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp j_z
        <+: rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp B := by
      rw [← h1, List.take_append_of_le_length hlen]
      exact List.take_prefix _ _
    obtain ⟨t', ht'⟩ := hpfx
    have hmemz : ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank j_z : ℕ)
        ∈ rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp j_z :=
      List.mem_of_getLast? hlastz
    have hmemz' : ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank j_z : ℕ)
        ∈ rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp B := by
      rw [← ht']; exact List.mem_append_left _ hmemz
    have hmemz'' : ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank j_z : ℕ)
        ∈ walkUp (macroStateSeqσ nba σs ms0 w htrans i).comp
          (macroStateSeqσ nba σs ms0 w htrans i).comp.arity B := by
      simp only [rankProfile, List.mem_reverse] at hmemz'
      exact hmemz'
    obtain ⟨u, hu_rk, hu_ge⟩ := walkUp_mem_rank_pos
      (macroStateSeqσ nba σs ms0 w htrans i).comp
      (macroStateSeqσ nba σs ms0 w htrans i).comp.arity B _ hmemz''
    have hueq : u = j_z :=
      (macroStateSeqσ nba σs ms0 w htrans i).comp.rank_injective
        (Fin.ext (by rw [hu_rk]))
    have hne : (j_z : ℕ) ≠ (B : ℕ) := by
      intro hcon
      have hcon' : j_z = B := Fin.ext hcon
      subst hcon'
      have ha := hjz_lt_k
      have hb := hB_rank
      have hc := h_step3_4 i hi
      omega
    omega

/-- **The `< k` merged-raw surjectivity at `z` (`hMval` of
    `k_never_red_res`, extracted):** below `z`'s merged rank every value is a
    merged raw (C1-singleton survival through the frozen value list). -/
private lemma k_never_red_res_Mval (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (ms0 : MacroStateAt Q)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ)
    (z : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity)
    (hne : 0 < (kresSlice nba σs ms0 w htrans i).length)
    (hz_lenM : (z : ℕ) < (kresMerged nba σs ms0 w htrans i hne).length)
    (hz_raw_lt : ((kresMerged nba σs ms0 w htrans i hne)[(z : ℕ)]'hz_lenM).r < k)
    (hdom_i : k ≤ (prune (kresStep nba σs ms0 w htrans i)).domRank)
    (h_val : ∀ v : ℕ, v < k → v ∈ (kresSlice nba σs ms0 w htrans i).map (·.r)) :
    ∀ v : ℕ, v < ((kresMerged nba σs ms0 w htrans i hne)[(z : ℕ)]'hz_lenM).r →
      v ∈ (kresMerged nba σs ms0 w htrans i hne).map (·.r) := by
  intro v hv
  simp only [kresStep, kresSlice, kresSpec, kresMerged] at *
  have hvk : v < k := by omega
  obtain ⟨e₀, he₀_mem, he₀_r⟩ := List.mem_map.mp (h_val v hvk)
  obtain ⟨n₀, hn₀, hn₀eq⟩ := List.mem_iff_getElem.mp he₀_mem
  have hn₀r : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n₀]'hn₀).r = v := by
    rw [hn₀eq]; exact he₀_r
  have hu₀ := mergeSlotOf_val (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
    (w i) σs hne) ⟨n₀, hn₀⟩
  have hminf := mergedEntry_rank_le_of_grp' (stepMergeSpec nba
    (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne) ⟨n₀, hn₀⟩
    ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n₀, hn₀⟩ : ℕ),
      mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n₀, hn₀⟩⟩ hu₀.symm
  have hkey : (mergedEntry (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n₀, hn₀⟩ : ℕ),
      mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n₀, hn₀⟩⟩).r
      = ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n₀]'hn₀).r := by
    obtain ⟨m, hm_grp, hm_r⟩ := mergedEntry_rank_mem (stepMergeSpec nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
      ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n₀, hn₀⟩ : ℕ),
      mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n₀, hn₀⟩⟩
    have hmlt : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[m]'m.isLt).r < k := by
      rw [← hm_r]
      exact Nat.lt_of_le_of_lt (hminf.trans hn₀r.le) hvk
    have hsing := (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).lt_k_single m (Nat.lt_of_lt_of_le hmlt hdom_i)
      ⟨n₀, hn₀⟩ (hm_grp.trans hu₀).symm
    have hn0m : n₀ = (m : ℕ) := hsing
    subst hn0m
    exact hm_r
  have hb0 : (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n₀, hn₀⟩ : ℕ)
      < (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne)).length :=
    (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n₀, hn₀⟩).isLt
  have hr3 : ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n₀, hn₀⟩ : ℕ)]'hb0).r = v :=
    (congrArg PreEntry.r (mergeSlice_getElem (stepMergeSpec nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
      ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n₀, hn₀⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n₀, hn₀⟩⟩ hb0)).trans (hkey.trans hn₀r)
  exact List.mem_map.mpr
    ⟨(mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n₀, hn₀⟩ : ℕ)]'hb0,
    List.getElem_mem hb0,
    hr3⟩

/-- **The k-never-red residual kill:** a witness `v'` strictly right of
    `e*`'s pruned slot with rank `< kcutLast` is impossible — the `< k`
    landing `z` on the
    new σ-path is the ψ-image of a `< k` old-chain member, which lies
    root-side of `B`, so its slot exceeds `σ(t) = v'`, contradicting `z ≤ v'`. -/
private lemma k_never_red_res (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ) (i₀ : ℕ) (hi₀_pos : 1 ≤ i₀)
    (hstable : ∀ i ≥ i₀, profileEqk k
      (profileAtσ nba σs w haccept ms0 hinit htrans i)
      (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (hdom_ev : ∀ i ≥ i₀, k ≤ (prune (kresStep nba σs ms0 w htrans i)).domRank)
    (hfrozen_ev : ∀ i ≥ i₀ - 1, k ≤
      (List.filter (fun e => e.r < k) (kresSlice nba σs ms0 w htrans i)).length)
    (h_step3_4 : ∀ i ≥ i₀, k ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i))
    (hi : i ≥ i₀)
    (pos_i : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (pos_i1 : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity)
    (n_s : ℕ)
    (hn_s : n_s < (kresSlice nba σs ms0 w htrans i).length)
    (h_hat_not : k ∉ List.map (fun x => x.r) (kresSlice nba σs ms0 w htrans i))
    (h_pr_nodup : (List.map (fun x => x.r) (kresSlice nba σs ms0 w htrans i)).Nodup)
    (hne : 0 < (kresSlice nba σs ms0 w htrans i).length)
    (h_arityσ : (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity =
      (kresNorm nba σs ms0 w htrans i hne).length)
    (hM_inj : ∀ (a b : ℕ) (ha : a < (kresMerged nba σs ms0 w htrans i hne).length)
      (hb : b < (kresMerged nba σs ms0 w htrans i hne).length),
      a ≠ b → (kresMerged nba σs ms0 w htrans i hne)[a].r ≠
        (kresMerged nba σs ms0 w htrans i hne)[b].r)
    (hMk : k ∉ List.map (fun x => x.r) (kresMerged nba σs ms0 w htrans i hne))
    (h_dist : ∀ (a b : ℕ) (ha : a < (kresSlice nba σs ms0 w htrans i).length)
      (hb : b < (kresSlice nba σs ms0 w htrans i).length), a ≠ b →
      ((kresSlice nba σs ms0 w htrans i)[a]'ha).r ≠
        ((kresSlice nba σs ms0 w htrans i)[b]'hb).r)
    (hu_s_val : ↑(mergeSlotOf (kresSpec nba σs ms0 w htrans i hne) ⟨n_s, hn_s⟩)
      = (kresSpec nba σs ms0 w htrans i hne).grp ⟨n_s, hn_s⟩)
    (hfin_eq : ↑(mergeSlotOf (kresSpec nba σs ms0 w htrans i hne) ⟨n_s, hn_s⟩) = (pos_i1 : ℕ))
    (h_at_i1 : profileAtσ nba σs w haccept ms0 hinit htrans (i + 1) =
      rankProfile (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1)
    (h_fact3 : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)) ≤
      ↑((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1))
    (h_meq : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (h_land_lt_k : ∀ (v' : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity), ↑pos_i1 <
        ↑v' →
      ↑((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank v') <
        kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) →
        ∃ z, ↑((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z) ∈
            rankProfile (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1 ∧
          ↑z ≤ ↑v' ∧ ↑((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z) < k)
    (h_mi_prof : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) ∈
      profileAtσ nba σs w haccept ms0 hinit htrans i)
    (B : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (hB_rank : ↑((macroStateSeqσ nba σs ms0 w htrans i).comp.rank B) =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i))
    (hn_n : (pos_i1 : ℕ) < (kresNorm nba σs ms0 w htrans i hne).length)
    (hrank_c : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ) =
      ((kresNorm nba σs ms0 w htrans i hne)[(pos_i1 : ℕ)]'hn_n).r)
    (hpool_le : k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize)
    (hklt : k < (macroStateSeqσ nba σs ms0 w htrans i).poolSize)
    (h_at' : profileAtσ nba σs w haccept ms0 hinit htrans i =
      rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i)
    (hB_slot_lt : 2 * (B : ℕ) + 1 < (kresStep nba σs ms0 w htrans i).length)
    (hB_r : ((kresStep nba σs ms0 w htrans i)[2 * (B : ℕ) + 1]'hB_slot_lt).r =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i))
    : ∀ (t : ℕ), (ht : t < (kresStep nba σs ms0 w htrans i).length) →
      (htle : t ≤ 2 * (B : ℕ) + 1) →
      (htne : ((kresStep nba σs ms0 w htrans i)[t]'ht).s.Nonempty) →
      ∀ n_v : ℕ, (hnv : n_v < (kresSlice nba σs ms0 w htrans i).length) →
      (hnslt : n_s < n_v) →
      (hrle : ((kresSlice nba σs ms0 w htrans i)[n_v]'hnv).r ≤
        kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)) →
      (hset : ((kresSlice nba σs ms0 w htrans i)[n_v]'hnv).s =
        ((kresStep nba σs ms0 w htrans i)[t]'ht).s) →
      False := by
  intro t ht htle htne n_v hnv hnslt hrle hset
  simp only [kresStep, kresSlice, kresSpec, kresMerged, kresNorm] at *
  have hps_disj := step_pairwise_disjoint nba
    (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
  have hdom_i : k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).domRank := hdom_ev i hi
  have hfz := hfrozen_ev i (by omega)
  -- (0) every value < k occurs as a pruned raw (frozen surjectivity
  --     through the merged-frozen bridge at i-1)
  have h_arity_ge : k ≤ (macroStateSeqσ nba σs ms0 w htrans i).comp.arity := by
    have har := macroStateSeqσ_poolSize_eq_arity nba σs ms0 w htrans i (by omega)
    rw [har]
    have hfz := hfrozen_ev i (by omega)
    have h2 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice.filter (fun e => e.r < k)).length
        ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice.length := List.length_filter_le _ _
    have h3 := normalize_length (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
    omega
  have h_val : ∀ v : ℕ, v < k →
      v ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice.map (·.r) :=
    pruned_ranks_dense_of_lt_k nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) k hdom_i
      h_arity_ge
      (macroStateSeqσ_rank_density nba σs ms0 w htrans i (by omega))
  -- the merged slot of n_v and the canonical bounds
  have huv_bnd : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).grp ⟨n_v, hnv⟩
      < (normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne))).length := by
    have h1 := (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_v, hnv⟩).isLt
    have h2 := normalize_length (mergeSlice (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))
    rw [mergeSlotOf_val] at h1
    omega
  have huv_bnd2 : (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)
      < (normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne))).length := huv_bnd
  have hubnd : (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)
      < (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)).length :=
    (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_v, hnv⟩).isLt
  have hgrp_s : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ) :=
    hu_s_val.symm.trans (hfin_eq)
  -- pos_i1 < the merged slot of n_v (the same-group case dies by
  -- the drop chain: everything collapses onto mᵢ, which the
  -- missing-k drop / missing-k membership kills)
  have huv_gt : (pos_i1 : ℕ) < (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).grp ⟨n_v, hnv⟩ := by
    by_contra hle
    have hmono := (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).mono ⟨n_s, hn_s⟩ ⟨n_v, hnv⟩ (Nat.le_of_lt hnslt)
    have heq : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne).grp ⟨n_v, hnv⟩ = (pos_i1 : ℕ) := by omega
    have hbnd : (pos_i1 : ℕ) <
        (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)).length := by
      have h1 := pos_i1.isLt
      have h2 := h_arityσ
      have h3 := normalize_length (mergeSlice (prune (step nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
        (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))
      have h4 := mergeSlice_length (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)
      omega
    have hpos_bnd : (pos_i1 : ℕ) < (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne).grpMax + 1 := by
      have h4 := mergeSlice_length (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)
      omega
    have hinf := mergedEntry_rank_le_of_grp' (stepMergeSpec nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne) ⟨n_v, hnv⟩
      ⟨(pos_i1 : ℕ), hpos_bnd⟩ heq
    have hME_p := congrArg PreEntry.r (mergeSlice_getElem (stepMergeSpec nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
      ⟨(pos_i1 : ℕ), hpos_bnd⟩ hbnd)
    have hE1 : ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)))[(pos_i1 : ℕ)]'hn_n).r
        ≤ ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne))[(pos_i1 : ℕ)]'hbnd).r :=
      normalize_dense_rank_le
          (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)) (pos_i1 : ℕ) hbnd hM_inj
    have hE2 : ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne))[(pos_i1 : ℕ)]'hbnd).r
        ≤ ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_v]'hnv).r := by
      rw [hME_p]
      exact hinf
    have hf3c := h_fact3
    rw [hrank_c] at hf3c
    have hme' := h_meq
    rcases Nat.lt_or_ge k (kcutLast k (profileAtσ nba σs w haccept ms0 hinit
        htrans i)) with hmik | hmike
    · have hME_p2 : ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne))[(pos_i1 : ℕ)]'hbnd).r
        = (mergedEntry (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨(pos_i1 : ℕ), hpos_bnd⟩).r :=
        congrArg PreEntry.r (mergeSlice_getElem (stepMergeSpec nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
          ⟨(pos_i1 : ℕ), hpos_bnd⟩ hbnd)
      have hdrop2 := normalize_dense_rank_le_of_missing
        (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)) hM_inj (pos_i1 : ℕ) hbnd _ hME_p2 k (by omega) hMk
      omega
    · have hm_eq : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) = k := by
        have hge := h_step3_4 i hi
        omega
      have hmemk : k ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice.map (·.r) :=
        List.mem_map.mpr ⟨((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice[n_v]'hnv), List.getElem_mem hnv, by omega⟩
      exact h_hat_not hmemk
  -- the rank at the merged slot of n_v is < mᵢ
  have hchain_v : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank
      (⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne).grp ⟨n_v, hnv⟩, huv_bnd⟩ :
        Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity) : ℕ)
      = ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)))[(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)]'huv_bnd2).r := by
    have h1c := macroTransition_rank_eq_r nba (macroStateSeqσ nba σs ms0 w htrans i)
      (w i) σs (htrans i (macroStateSeqσ nba σs ms0 w htrans i))
      (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩ : ℕ), huv_bnd2⟩)
    have h2c : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank
        (⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i) σs hne).grp ⟨n_v, hnv⟩, huv_bnd⟩ :
          Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity) : ℕ)
        = ((macroTransition nba (macroStateSeqσ nba σs ms0 w htrans i) (w i) σs
          (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).comp.rank
          (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i) σs hne) ⟨n_v, hnv⟩ : ℕ), huv_bnd2⟩) : ℕ) := rfl
    have h3c : ((transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
        (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).get
        (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_v, hnv⟩ : ℕ), huv_bnd2⟩ : Fin
          (transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
            (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).length)).r
        = ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)))[(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)]'huv_bnd2).r := rfl
    exact h2c.trans (h1c.trans h3c)
  have hNv : ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne)))[(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)]'huv_bnd2).r
      ≤ ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)]'hubnd).r :=
    normalize_dense_rank_le (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))
      (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩ : ℕ) hubnd hM_inj
  have hMv1 : ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)]'hubnd).r
      = (mergedEntry (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_v, hnv⟩⟩).r :=
    congrArg PreEntry.r (mergeSlice_getElem (stepMergeSpec nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
      ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_v, hnv⟩⟩ hubnd)
  have hMv : ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)]'hubnd).r
      ≤ ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n_v]'hnv).r := by
    rw [hMv1]
    exact mergedEntry_rank_le_of_grp' (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_v, hnv⟩
      ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_v, hnv⟩⟩
      (mergeSlotOf_val (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_v, hnv⟩).symm
  have hrle' : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank
      (⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne).grp ⟨n_v, hnv⟩, huv_bnd⟩ :
        Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity) : ℕ)
      < kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
    rw [hchain_v]
    rcases Nat.lt_or_ge ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_v]'hnv).r
        (kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)) with hlt | hge
    · omega
    · rcases Nat.lt_or_ge k (kcutLast k (profileAtσ nba σs w haccept ms0 hinit
          htrans i)) with hmik | hmike
      · by_cases hklt : k <
          ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i) σs hne))[(mergeSlotOf
                (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)]'hubnd).r
        · have hdropv := normalize_dense_rank_le_of_missing
            (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i) σs hne)) hM_inj
            (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i) σs hne) ⟨n_v, hnv⟩ : ℕ) hubnd
            ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i) σs hne))[(mergeSlotOf
                (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i) σs hne) ⟨n_v, hnv⟩ : ℕ)]'hubnd).r rfl k hklt hMk
          omega
        · omega
      · have hm_eq : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) = k := by
          have hge2 := h_step3_4 i hi
          omega
        have hmemk : k ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i))).slice.map (·.r) :=
          List.mem_map.mpr ⟨((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i))).slice[n_v]'hnv), List.getElem_mem hnv, by omega⟩
        exact absurd hmemk h_hat_not
  -- (1) the landing
  obtain ⟨z, hz_mem, hz_le, hz_rk⟩ := h_land_lt_k
    (⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne).grp ⟨n_v, hnv⟩, huv_bnd⟩ :
      Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity)
    huv_gt hrle'
  have hzle' : (z : ℕ) ≤ (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).grp ⟨n_v, hnv⟩ := hz_le
  have hz_lenM : (z : ℕ) < (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne)).length := by
    have h1 := z.isLt
    have h2 := h_arityσ
    have h3 := normalize_length (mergeSlice (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))
    omega
  have hz_nlen : (z : ℕ) < (normalize (mergeSlice (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))).length := by
    have h1 := z.isLt
    have h2 := h_arityσ
    omega
  have hrank_z : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ)
      = ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne)))[(z : ℕ)]'hz_nlen).r := by
    have h1c := macroTransition_rank_eq_r nba (macroStateSeqσ nba σs ms0 w htrans i)
      (w i) σs (htrans i (macroStateSeqσ nba σs ms0 w htrans i))
      (⟨(z : ℕ), hz_nlen⟩)
    have h2c : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ)
        = ((macroTransition nba (macroStateSeqσ nba σs ms0 w htrans i) (w i) σs
          (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).comp.rank
          (⟨(z : ℕ), hz_nlen⟩) : ℕ) := rfl
    have h3c : ((transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
        (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).get
        (⟨(z : ℕ), hz_nlen⟩ : Fin (transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).length)).r
        = ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne)))[(z : ℕ)]'hz_nlen).r := rfl
    exact h2c.trans (h1c.trans h3c)
  -- (2σ) z's merged raw is < k (the merged-frozen bridge)
  have hz_raw_lt : ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(z : ℕ)]'hz_lenM).r < k := by
    by_contra hcon
    have h1 : k ≤ ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne))[(z : ℕ)]'hz_lenM).r := Nat.not_lt.mp hcon
    have hfzM := merged_frozen_of_pruned k
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
      hdom_i h_pr_nodup hfz
    have h2 := normalize_dense_rank_ge_of_frozen (mergeSlice (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))
      k (z : ℕ) hz_lenM h1 hfzM
    rw [← hrank_z] at h2
    omega
  -- (3σ) every value < k occurs as a merged raw (C1-singleton survival)
  have hMval : ∀ v : ℕ, v <
      ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(z : ℕ)]'hz_lenM).r →
      v ∈ (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne)).map (·.r) :=
    k_never_red_res_Mval nba σs w ms0 htrans k i z hne hz_lenM hz_raw_lt
      hdom_i h_val
  -- (3σ') dense = raw at z (below k)
  have hz_dense :
      ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne)))[(z : ℕ)]'hz_nlen).r
      = ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(z : ℕ)]'hz_lenM).r := by
    have hkey := normalize_dense_rank_eq_of_lt_k (mergeSlice (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))
      hM_inj (z : ℕ) hz_lenM hMval
    convert hkey using 2
  -- (4σ) z's group member n': its pruned rank is z's raw (< k)
  have hbndz : (z : ℕ) < (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).grpMax + 1 := by
    have h := mergeSlice_length (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne)
    omega
  have hsetne : ({x | ∃ ii : Fin (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice.length, (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).grp ii = (z : ℕ) ∧
      ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[ii]'ii.isLt).r = x} : Set ℕ).Nonempty := by
    obtain ⟨ii, hii⟩ := (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).grp_surj (z : ℕ) (Nat.lt_succ_iff.mp hbndz)
    exact ⟨((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[ii]'ii.isLt).r, ii, hii, rfl⟩
  obtain ⟨n', hn'grp, hn'r⟩ := Nat.sInf_mem hsetne
  have hn' : (n' : ℕ) < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice.length := n'.isLt
  have hn'r_M : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n']'hn').r
      = ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(z : ℕ)]'hz_lenM).r := by
    rw [hn'r]
    exact ((congrArg PreEntry.r (mergeSlice_getElem
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
      ⟨(z : ℕ), hbndz⟩ hz_lenM)).symm).trans rfl
  have hn'lt : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n']'hn').r < k := by omega
  -- (4aσ) provenance: the raw comes from a nonempty step entry e
  have hz_r_mem : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n']'hn').r
      ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice.map (·.r) :=
    List.mem_map.mpr ⟨_, List.getElem_mem hn', rfl⟩
  have htrack := consolidated_rank_tracking
    (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) _ hz_r_mem
  rcases htrack with h_rae | ⟨e, he_mem, he_ne, he_r⟩
  · exfalso
    have h_green : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n']'hn').r
        ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).green :=
      (green_iff_in_slice_and_ranksAtEmpty (step nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) _).mpr
        ⟨hz_r_mem, h_rae⟩
    have hdom := domRank_le_of_green (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) _ h_green
    omega
  -- (5σ) e is RC(j_z)'s entry with (c_i.rank j_z) = e.r
  have her : e.r < k := by rw [he_r]; exact hn'lt
  have he_pool : e.r < (macroStateSeqσ nba σs ms0 w htrans i).poolSize := by
    have h2 := hpool_le; omega
  obtain ⟨j_z, hjz_s, hjz_r⟩ := step_rank_lt_poolSize_is_rightChild nba
    (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) e he_mem he_pool
  -- (6σ) e survives exactly; its survivor is n' itself
  have hstep_uniq : ∀ e' ∈ (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i)), e'.s = e.s → e'.r = e.r :=
    fun e' he' hs' => step_rank_eq_of_set_eq nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) e e' he_mem he' hs' he_ne
  obtain ⟨ez, hez_mem, hez_set, hez_r⟩ :=
    prune_preserves_low_rank_nonempty (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) e he_mem he_ne
      hstep_uniq (by have h1 := her; have h2 := hdom_i; omega)
  obtain ⟨n_z, hn_z, hn_z_eq⟩ := List.mem_iff_getElem.mp hez_mem
  have hn_zlen : n_z < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice.length := hn_z
  have h_same_raw : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n_z]'hn_zlen).r
      = ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n']'hn').r := by
    have h1 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_z]'hn_zlen).r = e.r := by
      rw [hn_z_eq]; exact hez_r
    rw [h1, he_r]
  have hez_eq : n_z = n' := by
    by_contra hne
    exact h_dist n_z n' hn_zlen hn' hne h_same_raw
  subst hez_eq
  have hz_set : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n']'hn').s
    = rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp j_z (w i) := by
    have h1 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n']'hn').s = e.s := by
      have hE : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice[n']'hn')
          = ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice[(n' : ℕ)]'hn') := rfl
      rw [hE, hn_z_eq]
      exact hez_set
    rw [h1, hjz_s]
  -- (7) j_z's rank = z's dense rank = z's raw, hence on the OLD profile
  have hjz_rank : ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank j_z : ℕ)
      = ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ) := by
    rw [← hjz_r, he_r, hn'r_M, ← hz_dense, ← hrank_z]
  have hz_in_cut : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ)
      ∈ kcut k (rankProfile
        (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1) :=
    kcut_mem_lt
      (rankProfile_strictly_increasing
        (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1) hz_mem hz_rk
  have hcut_eq : kcut k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1))
      = kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i) := (hstable i hi).symm
  have hjz_prof : ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank j_z : ℕ)
      ∈ rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i := by
    have h1 : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ)
        ∈ kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
      rw [← hcut_eq, h_at_i1]
      exact hz_in_cut
    rw [h_at', ← hjz_rank] at h1
    exact kcut_subset_self k _ _ h1
  -- (7') j_z lies root-side of B: index j_z > B
  have hjz_lt_k : (macroStateSeqσ nba σs ms0 w htrans i).comp.rank j_z < k := by
    rw [hjz_rank]; exact hz_rk
  have hjz_gt_B : (B : ℕ) < (j_z : ℕ) :=
      k_never_red_res_jz_gt_B nba σs w haccept ms0 hinit htrans k i i₀ hi h_step3_4 pos_i B j_z
          hB_rank h_at' h_mi_prof hjz_prof hjz_lt_k
  -- (8σ) the slot order: n' = fcount(2 j_z+1) > fcount(t) = n_v, and
  -- the merged slot of n_v is < z (mono + C1-strict) — contra z ≤ u_v
  have hjz21 : 2 * (j_z : ℕ) + 1 < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i)).length := by
    obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
      (step_getElem?_rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) j_z)
    exact hbound
  obtain ⟨hB2, hB2get⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) j_z)
  have hfull : ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[2 * (j_z : ℕ) + 1]'hjz21 : PreEntry Q) =
    ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[2 * (j_z : ℕ) + 1]'hB2 : PreEntry Q) := rfl
  have hent_s : ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[2 * (j_z : ℕ) + 1]'hjz21).s
    = rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp j_z (w i) := by
    rw [hfull, hB2get]
  have hne21 : ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[2 * (j_z : ℕ) + 1]'hjz21).s.Nonempty := by
    rw [hent_s]
    have hmem : (⟨rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp j_z
        (w i), (macroStateSeqσ nba σs ms0 w htrans i).comp.rank j_z⟩ :
        PreEntry Q) ∈ (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) :=
      rightChild_rank_is_original nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        j_z (w i)
    exact nonempty_of_rank_lt_domRank _ _ hmem
      (by rw [hjz_rank]; exact hz_rk.trans_le hdom_i)
  have hz_slot : (n' : ℕ) =
      List.length (List.filter (fun e : PreEntry Q => e.s.Nonempty)
        ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).take
          (2 * (j_z : ℕ) + 1))) :=
    prune_slice_slot_eq_filter_count
      (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hps_disj
      (2 * (j_z : ℕ) + 1) hjz21 hne21 (n' : ℕ) hn'
      (hz_set.trans hent_s.symm)
  have hv_slot : (n_v : ℕ) =
      List.length (List.filter (fun e : PreEntry Q => e.s.Nonempty)
        ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).take t)) :=
    prune_slice_slot_eq_filter_count
      (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hps_disj
      t ht htne (n_v : ℕ) hnv hset
  have hσ := filter_nonempty_position_lt
    (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))
    t (2 * (j_z : ℕ) + 1) ht hjz21 (by omega) htne
  rw [← hz_slot, ← hv_slot] at hσ
  have hnslt2 : n_v < n' := by omega
  have hmono2 := (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
    (w i) σs hne).mono ⟨n_v, hnv⟩ ⟨n', hn'⟩ (Nat.le_of_lt hnslt2)
  have hstrict : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne).grp ⟨n_v, hnv⟩ < (z : ℕ) := by
    rcases Nat.lt_or_ge ((stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne).grp ⟨n_v, hnv⟩) (z : ℕ) with h | h
    · exact h
    · have hn'grp2 : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne).grp ⟨n', hn'⟩ = (z : ℕ) := hn'grp
      have hn'veq : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne).grp ⟨n_v, hnv⟩
        = (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne).grp ⟨n', hn'⟩ := by omega
      have hsing := (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne).lt_k_single ⟨n', hn'⟩
        (by exact Nat.lt_of_lt_of_le hn'lt hdom_i) ⟨n_v, hnv⟩ hn'veq
      have hsing2 : (n_v : ℕ) = (n' : ℕ) := hsing
      omega
  omega

/-- **The `n_s < v''` order fact of the k-never-red tail (extracted):**
    the survivor of the nonempty mᵢ-entry sits right of the σ-slot. -/
private lemma k_never_red_tail_ord (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ)
    (pos_i1 : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity)
    (n_s : ℕ)
    (hn_s : n_s < (kresSlice nba σs ms0 w htrans i).length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (he_star : e_star ∈ (kresStep nba σs ms0 w htrans i))
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s_eq : ((kresSlice nba σs ms0 w htrans i)[n_s]'hn_s) = e_s)
    (h_rho_star : (acceptingRun nba w haccept) (i + 1) ∈ e_star.s)
    (hne : 0 < (kresSlice nba σs ms0 w htrans i).length)
    (h_rho_pruned_ns : (acceptingRun nba w haccept) (i + 1) ∈
      ((kresSlice nba σs ms0 w htrans i)[n_s]'hn_s).s)
    (h_gt : ∀ e' ∈ (kresSlice nba σs ms0 w htrans i), e'.s = e_star.s → k < e'.r)
    (B : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (hB_slot_lt : 2 * (B : ℕ) + 1 < (kresStep nba σs ms0 w htrans i).length)
    (hB_r : ((kresStep nba σs ms0 w htrans i)[2 * (B : ℕ) + 1]'hB_slot_lt).r =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i))
    (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (kresNorm nba σs ms0 w htrans i hne).length)
    (hrank_c : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ) =
      ((kresNorm nba σs ms0 w htrans i hne)[(pos_i1 : ℕ)]'hn_n).r)
    (h_fact3 : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)) ≤
      ↑((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1))
    (h_meq : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (h_dropσ : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ) ≤
      ((kresSlice nba σs ms0 w htrans i)[n_s]'hn_s).r - 1)
    (p : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (h2p : 2 * (p : ℕ) < (kresStep nba σs ms0 w htrans i).length)
    (h2p1 : 2 * (p : ℕ) + 1 < (kresStep nba σs ms0 w htrans i).length)
    (hp_le : (p : ℕ) ≤ (pos_i : ℕ))
    (h_slot : (kresStep nba σs ms0 w htrans i)[2 * (p : ℕ)] = e_star ∨
      (kresStep nba σs ms0 w htrans i)[2 * (p : ℕ) + 1] = e_star)
    (e_v : PreEntry Q)
    (he_v_set : e_v.s = ((kresStep nba σs ms0 w htrans i)[2 * (B : ℕ) + 1]'hB_slot_lt).s)
    (v'' : ℕ) (hv''_lt : v'' < (kresSlice nba σs ms0 w htrans i).length)
    (hv''_eq : ((kresSlice nba σs ms0 w htrans i)[v'']'hv''_lt) = e_v)
    (hRCB : ((kresStep nba σs ms0 w htrans i)[2 * (B : ℕ) + 1].s).Nonempty) :
    n_s < v'' := by
  simp only [kresStep, kresSlice, kresNorm] at *
  have hstep_disj := step_pairwise_disjoint nba
    (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
  have hps_star : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n_s]'hn_s).s = e_star.s :=
    (congrArg PreEntry.s hn_s_eq).trans he_s_s
  have hv''_set : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[v'']'hv''_lt).s =
    ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[2 * (B : ℕ) + 1]'hB_slot_lt).s := by
    rw [hv''_eq]
    exact he_v_set
  rcases h_slot with hE | hE
  · exact prune_survivor_index_lt
      (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hstep_disj
      h2p hB_slot_lt (by have h1 := hp_le; have h2 := hB_ge; omega)
      (by rw [hE]; exact hne_star) hRCB hn_s hv''_lt
      (by rw [hps_star, hE]) hv''_set
  · rcases Nat.lt_or_ge (p : ℕ) (B : ℕ) with hpb | hpB
    · exact prune_survivor_index_lt
        (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hstep_disj
        h2p1 hB_slot_lt (by omega)
        (by rw [hE]; exact hne_star) hRCB hn_s hv''_lt
        (by rw [hps_star, hE]) hv''_set
    · -- p = B: e* = the mᵢ-entry itself; the skeleton chain kills
      have hpB_eq : (B : ℕ) = (p : ℕ) := by omega
      have hBp : B = p := Fin.ext hpB_eq
      subst hBp
      have he_r : e_star.r = kcutLast k (profileAtσ nba σs w haccept ms0 hinit
          htrans i) := by
        rw [← hE]; exact hB_r
      obtain ⟨e_s2, he_s2_mem, he_s2_set, he_s2_rle⟩ :=
        nonempty_entry_survives_prune_rank_le
          (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) e_star
          he_star hne_star
      have hps2 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice[n_s]'hn_s).r = e_s2.r := by
        have hstep_pair := prune_slice_pairwise_disjoint
          (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))
          hstep_disj
        obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp he_s2_mem
        have hsame2 : nE2 = n_s :=
          prune_slice_slot_eq_of_shared_mem hstep_pair hnE2 hn_s
            (by rw [hnE2_eq, he_s2_set]; exact h_rho_star) h_rho_pruned_ns
        subst hsame2
        have hpe2 : hnE2 = hn_s := Subsingleton.elim _ _
        rw [hpe2] at hnE2_eq
        rw [hnE2_eq]
      -- the skeleton chain: mᵢ ≤ α~-new ≤ α~-pruned − 1, while
      -- α~-pruned = e_s2.r ≤ e*.r = mᵢ and α~-pruned > k ≥ 0.
      have hchain1 : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) ≤
          ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i) σs hne)))[(pos_i1 : ℕ)]'hn_n).r := by
        have h1' := h_fact3
        rw [hrank_c] at h1'
        rw [h_meq]
        exact h1'
      have hchain2 : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) ≤
          ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i))).slice[n_s]'hn_s).r - 1 :=
        hchain1.trans h_dropσ
      have hRpos : 0 < ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice[n_s]'hn_s).r :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (h_gt _ (List.getElem_mem hn_s)
          ((congrArg PreEntry.s hn_s_eq).trans he_s_s))
      have h8 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice[n_s]'hn_s).r ≤
          kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
        rw [hps2]
        exact le_trans he_s2_rle he_r.le
      have hcon : (kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)) <
          (kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)) :=
        lt_of_le_of_lt hchain2
          (lt_of_lt_of_le (Nat.sub_lt hRpos (by omega)) h8)
      exact absurd hcon (Nat.lt_irrefl _)

/-- **The k-never-red tail:** the `hRCB` case split consuming the case-2
  fact and the residual kill. -/
private lemma k_never_red_tail (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ)
    (pos_i1 : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity)
    (n_s : ℕ)
    (hn_s : n_s < (kresSlice nba σs ms0 w htrans i).length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (he_star : e_star ∈ (kresStep nba σs ms0 w htrans i))
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s_eq : ((kresSlice nba σs ms0 w htrans i)[n_s]'hn_s) = e_s)
    (h_rho_star : (acceptingRun nba w haccept) (i + 1) ∈ e_star.s)
    (hne : 0 < (kresSlice nba σs ms0 w htrans i).length)
    (h_rho_pruned_ns : (acceptingRun nba w haccept) (i + 1) ∈
      ((kresSlice nba σs ms0 w htrans i)[n_s]'hn_s).s)
    (h_gt : ∀ e' ∈ (kresSlice nba σs ms0 w htrans i), e'.s = e_star.s → k < e'.r)
    (B : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (hB_slot_lt : 2 * (B : ℕ) + 1 < (kresStep nba σs ms0 w htrans i).length)
    (hB_r : ((kresStep nba σs ms0 w htrans i)[2 * (B : ℕ) + 1]'hB_slot_lt).r =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i))
    (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (kresNorm nba σs ms0 w htrans i hne).length)
    (hrank_c : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ) =
      ((kresNorm nba σs ms0 w htrans i hne)[(pos_i1 : ℕ)]'hn_n).r)
    (h_fact3 : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)) ≤
      ↑((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1))
    (h_meq : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (h_dropσ : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ) ≤
      ((kresSlice nba σs ms0 w htrans i)[n_s]'hn_s).r - 1)
    (p : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (h2p : 2 * (p : ℕ) < (kresStep nba σs ms0 w htrans i).length)
    (h2p1 : 2 * (p : ℕ) + 1 < (kresStep nba σs ms0 w htrans i).length)
    (hp_le : (p : ℕ) ≤ (pos_i : ℕ))
    (h_slot : (kresStep nba σs ms0 w htrans i)[2 * (p : ℕ)] = e_star ∨
      (kresStep nba σs ms0 w htrans i)[2 * (p : ℕ) + 1] = e_star)
    (h_case2 : ∀ nE : ℕ, (hnE : nE < (kresStep nba σs ms0 w htrans i).length) →
      (hnEj : nE < 2 * (B : ℕ) + 1) →
      ((kresStep nba σs ms0 w htrans i)[nE]'hnE) = e_star →
      (∀ m, nE < m → m < 2 * (B : ℕ) + 1 →
        ∀ hm : m < (kresStep nba σs ms0 w htrans i).length,
        ¬ (((kresStep nba σs ms0 w htrans i)[m]'hm).s.Nonempty)) →
      ¬ (((kresStep nba σs ms0 w htrans i)[2 * (B : ℕ) + 1]'hB_slot_lt).s.Nonempty) →
      False)
    (h_res : ∀ (t : ℕ), (ht : t < (kresStep nba σs ms0 w htrans i).length) →
      (htle : t ≤ 2 * (B : ℕ) + 1) →
      (htne : ((kresStep nba σs ms0 w htrans i)[t]'ht).s.Nonempty) →
      ∀ n_v : ℕ, (hnv : n_v < (kresSlice nba σs ms0 w htrans i).length) →
      (hnslt : n_s < n_v) →
      (hrle : ((kresSlice nba σs ms0 w htrans i)[n_v]'hnv).r ≤
        kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)) →
      (hset : ((kresSlice nba σs ms0 w htrans i)[n_v]'hnv).s =
        ((kresStep nba σs ms0 w htrans i)[t]'ht).s) →
      False) :
    False := by
  simp only [kresStep, kresSlice, kresNorm] at *
  have h_res3 : ∀ lo : ℕ, lo < 2 * (B : ℕ) + 1 →
      (∃ hlo' : lo < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i)).length,
        ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))[lo]'hlo') = e_star) →
      ¬(((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))[2 * (B : ℕ) + 1]'hB_slot_lt).s.Nonempty) →
      (∃ m, lo < m ∧ m < 2 * (B : ℕ) + 1 ∧ ∃ hm : m <
        (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i)).length,
        ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))[m]'hm).s.Nonempty) → False :=
    k_never_red_res3 nba σs w haccept ms0 hinit htrans k i B hB_slot_lt n_s
      h_res e_star hne_star e_s he_s_s hn_s hn_s_eq hB_r
  -- The mᵢ-rank's holder case split (rank-provenance):
  by_cases hRCB : ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[2 * (B : ℕ) + 1]'hB_slot_lt).s.Nonempty
  · -- case 1: the mᵢ-entry survives right of e*. Its survivor is
    -- the v′ for h_res: index v'', new rank < mᵢ (when mᵢ > k),
    -- position > pos_i1 (the pruned-index→slot order bridge).
    obtain ⟨e_v, he_v_mem, he_v_set, he_v_rle⟩ :=
      nonempty_entry_survives_prune_rank_le
        (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))
        ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))[2 * (B : ℕ) + 1]'hB_slot_lt)
        (List.getElem_mem hB_slot_lt) hRCB
    obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp he_v_mem
    have hv''_ord : n_s < v'' :=
        k_never_red_tail_ord nba σs w haccept ms0 hinit htrans k i pos_i1 n_s hn_s e_star hne_star
            he_star e_s he_s_s hn_s_eq h_rho_star hne h_rho_pruned_ns h_gt B hB_slot_lt hB_r hB_ge
            hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le h_slot e_v he_v_set v'' hv''_lt
            hv''_eq hRCB
    have hrle'' : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[v'']'hv''_lt).r
        ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
      have h1 := he_v_rle
      have h2 := hB_r
      have h3 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice[v'']'hv''_lt).r = e_v.r := by
        rw [hv''_eq]
      omega
    exact (h_res (2 * (B : ℕ) + 1) hB_slot_lt (Nat.le_refl _) hRCB v'' hv''_lt
    hv''_ord hrle'' (by rw [hv''_eq]; exact he_v_set)).elim
  · -- the mᵢ-entry is empty: the rank relocates onto the closest
    -- nonempty left of 2B+1, which is ≥ e*'s slot.
    rcases h_slot with hE | hE
    · -- e* = LC(p), slot 2p (2p < 2B+1 always)
      by_cases hbet : ∃ m, 2 * (p : ℕ) < m ∧ m < 2 * (B : ℕ) + 1 ∧
        ∃ hm : m < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i)).length, ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))[m]'hm).s.Nonempty
      · -- case 3: the closest such nonempty's survivor = the v′
        exact (h_res3 (2 * (p : ℕ))
          (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p, hE⟩ hRCB hbet).elim
      · -- case 2: α~ ≤ mᵢ — the skeleton contradicts
        have hbet2 : ∀ m, 2 * (p : ℕ) < m → m < 2 * (B : ℕ) + 1 → ∀ hm : m <
            (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i)).length,
            ¬ (((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i))[m]'hm).s.Nonempty) := by
          intro m hm1 hm2 hmlen hcon
          exact hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (2 * (p : ℕ)) h2p (by omega) hE hbet2 hRCB).elim
    · -- e* = RC(p), slot 2p+1; p < B here (else e* = the mᵢ-entry,
      -- nonempty, contradicting hRCB)
      have hpb : (p : ℕ) < (B : ℕ) := by
        by_contra hcon
        push Not at hcon
        have hpeq : (B : ℕ) = (p : ℕ) := by
          have h1 := hp_le
          have h2 := hB_ge
          omega
        have hE4 : ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i))[2 * (B : ℕ) + 1]'hB_slot_lt) = e_star := by
          have hBp : B = p := Fin.ext hpeq
          subst hBp
          exact hE
        exact hRCB (by rw [hE4]; exact hne_star)
      by_cases hbet : ∃ m, 2 * (p : ℕ) + 1 < m ∧ m < 2 * (B : ℕ) + 1 ∧
        ∃ hm : m < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i)).length, ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))[m]'hm).s.Nonempty
      · -- case 3: the closest such nonempty's survivor = the v′
        exact (h_res3 (2 * (p : ℕ) + 1)
          (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p1, hE⟩ hRCB hbet).elim
      · -- case 2: α~ ≤ mᵢ — the skeleton contradicts
        have hbet2 : ∀ m, 2 * (p : ℕ) + 1 < m → m < 2 * (B : ℕ) + 1 → ∀ hm : m <
            (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i)).length,
            ¬ (((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i))[m]'hm).s.Nonempty) := by
          intro m hm1 hm2 hmlen hcon
          exact hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (2 * (p : ℕ) + 1) h2p1 (by omega) hE hbet2 hRCB).elim


/-- **The k-never-red case-2 kill (`h_case2` of `k_never_redσ_lt_pool`,
    extracted):** if the mᵢ-entry is empty and every entry strictly between
    `e*`'s slot and it is empty, the σ-slot's survivor is the mᵢ-entry's
    survivor, forcing `α~ ≤ mᵢ` — contradiction. -/
private lemma k_never_red_case2 (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ)
    (pos_i1 : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity)
    (n_s : ℕ)
    (hn_s : n_s < (kresSlice nba σs ms0 w htrans i).length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (h_rho_star : (acceptingRun nba w haccept) (i + 1) ∈ e_star.s)
    (hne : 0 < (kresSlice nba σs ms0 w htrans i).length)
    (h_rho_pruned_ns : (acceptingRun nba w haccept) (i + 1) ∈
      ((kresSlice nba σs ms0 w htrans i)[n_s]'hn_s).s)
    (hgrp_gt : ∀ (i' : Fin (kresSlice nba σs ms0 w htrans i).length),
      (kresSpec nba σs ms0 w htrans i hne).grp i' =
        (kresSpec nba σs ms0 w htrans i hne).grp ⟨n_s, hn_s⟩ →
        k < ((kresSlice nba σs ms0 w htrans i)[i']).r)
    (B : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (hB_slot_lt : 2 * (B : ℕ) + 1 < (kresStep nba σs ms0 w htrans i).length)
    (hB_r : ((kresStep nba σs ms0 w htrans i)[2 * (B : ℕ) + 1]'hB_slot_lt).r =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i))
    (h_fact3 : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)) ≤
      ↑((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1))
    (h_meq : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) =
      kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (h_dropσ : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ) ≤
      ((kresSlice nba σs ms0 w htrans i)[n_s]'hn_s).r - 1) :
    ∀ nE : ℕ, (hnE : nE < (kresStep nba σs ms0 w htrans i).length) →
      (hnEj : nE < 2 * (B : ℕ) + 1) →
      ((kresStep nba σs ms0 w htrans i)[nE]'hnE) = e_star →
      (∀ m, nE < m → m < 2 * (B : ℕ) + 1 →
        ∀ hm : m < (kresStep nba σs ms0 w htrans i).length,
        ¬ (((kresStep nba σs ms0 w htrans i)[m]'hm).s.Nonempty)) →
      ¬ (((kresStep nba σs ms0 w htrans i)[2 * (B : ℕ) + 1]'hB_slot_lt).s.Nonempty) →
      False := by
  intro nE hnE hnEj hgetE hbetween hemptyB
  simp only [kresStep, kresSlice, kresSpec] at *
  obtain ⟨s, hs_mem, hs_set, hs_rle⟩ :=
    prune_survivor_le_of_empty_between
      (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) nE
      (2 * (B : ℕ) + 1) hnE hB_slot_lt hnEj
      (by rw [hgetE]; exact hne_star) hemptyB hbetween
  rw [hgetE] at hs_set
  have h_slice : (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice =
      (pruneWalk (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) none []
        (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  have hs_prune : s ∈ (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice := by
    rw [h_slice]; exact List.mem_reverse.mpr hs_mem
  obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp hs_prune
  -- s is the σ-slot's survivor (same set, pairwise disjointness)
  have hsame2 : nE2 = n_s :=
    prune_slice_slot_eq_of_shared_mem
      (prune_slice_pairwise_disjoint
        (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))
        (step_pairwise_disjoint nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)))
      hnE2 hn_s (by rw [hnE2_eq, hs_set]; exact h_rho_star) h_rho_pruned_ns
  have halpha_le : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n_s]'hn_s).r
      ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
    have h1 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_s]'hn_s).r
        = ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice[nE2]'hnE2).r := by
      subst hsame2
      rfl
    rw [h1, hnE2_eq]
    exact hs_rle.trans hB_r.le
  have h3 := h_fact3
  have hme := h_meq
  have hdr := h_dropσ
  have h_alpha_gt : k < ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[n_s]'hn_s).r := hgrp_gt ⟨n_s, hn_s⟩ rfl
  omega

/-- **The k-never-red case `k < poolSize` (thesis step 4, det:1518–1532):**
    the rank-`k` entry is the right child of `j₀`; the positional analysis
    (`j₀ < p`, the between-slots absorber, or the ψ-slot transport) forces
    `mᵢ > k`, whose boundary rank then contradicts the k-cut stability.
    Extracted from `k_never_redσ`. -/
private lemma k_never_redσ_lt_pool (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i₀ : ℕ) (hi₀_pos : 1 ≤ i₀)
    (hstable : ∀ i ≥ i₀, profileEqk k
      (profileAtσ nba σs w haccept ms0 hinit htrans i)
      (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (hdom_ev : ∀ i ≥ i₀,
      k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).domRank)
    (hpool_ev : ∀ i ≥ i₀, k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize)
    (hfrozen_ev : ∀ i ≥ i₀ - 1, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice))
    (h_step3_4 : ∀ i ≥ i₀,
      k ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i))
    (i : ℕ) (hi : i ≥ i₀)
    (hdom_eq : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k)
    (hk_red : k ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red)
    (hkpool : ¬ k = (macroStateSeqσ nba σs ms0 w htrans i).poolSize) :
    False := by
  let ps_i := step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
  have hdom : k ≤ (prune ps_i).domRank := hdom_ev i hi
  --     empty; the run state's entry e* survives with pruned rank
  --     > k (death lemma + k ∈ red), and the live case α~(e*) > k
  --     ⟹ mᵢ₊₁ ≤ new-rank(σ) < α~(e*) remains to be closed against
  --     mᵢ = mᵢ₊₁ (hstable) — see PLAN.md WP-2 item 6.
  have hpool_le : k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize :=
    hpool_ev i hi
  have hklt : k < (macroStateSeqσ nba σs ms0 w htrans i).poolSize := by omega
  -- k ∈ img(α̂) (the first red_iff component) exhibits the entry.
  obtain ⟨h_hat, h_hat_not⟩ := (red_iff ps_i k).mp hk_red
  obtain ⟨e_k, he_k, hr_k⟩ := imgAlphaHat_rank_of_entry ps_i k h_hat
  -- e_k is the right child of the position j₀ with rank k.
  obtain ⟨j₀, hj₀s, hj₀r⟩ := step_rank_lt_poolSize_is_rightChild nba
    (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) e_k he_k
    (by rw [hr_k]; exact hklt)
  -- e_k is EMPTY (rank_k_step_entry_empty).
  have h_empty := rank_k_step_entry_empty nba
    (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) k hdom_eq hk_red
    e_k he_k hr_k
  -- The run state's successor entry e* at the reducedSucc
  -- position p ≤ pos_i.
  obtain ⟨pos_i, p, hidx_i, h_rho_in_pos_i, hp_le, hp_lr⟩ :=
    run_succ_in_step_entryσ nba σs w haccept ms0 hinit htrans i
  -- e* is the LC(p) or RC(p) step entry; it contains ρ(i + 1),
  -- hence is nonempty.  The witness also records e*'s slot index
  -- (2p for the left child, 2p+1 for the right child).
  have hlen_step : (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).length
      = 2 * (macroStateSeqσ nba σs ms0 w htrans i).comp.arity :=
    step_length nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
  have h2p : 2 * (p : ℕ) < (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).length := by
    rw [hlen_step]; have := p.isLt; omega
  have h2p1 : 2 * (p : ℕ) + 1 < (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).length := by
    rw [hlen_step]; have := p.isLt; omega
  have h_lc_or_rc : (acceptingRun nba w haccept (i + 1)
        ∈ leftChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i)
      ∨ acceptingRun nba w haccept (i + 1)
        ∈ rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i))
      ∧ ∃ e_star : PreEntry Q, e_star ∈ step nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) ∧
        e_star.s.Nonempty ∧
        acceptingRun nba w haccept (i + 1) ∈ e_star.s ∧
        ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))[2 * (p : ℕ)]'h2p
            = e_star
          ∨ (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))[2 * (p : ℕ) + 1]'h2p1
            = e_star) := by
    rcases hp_lr with hL | hR
    · refine ⟨Or.inl hL, ?_⟩
      exact ⟨⟨leftChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i),
        (macroStateSeqσ nba σs ms0 w htrans i).poolSize + (p : ℕ)⟩,
        List.mem_iff_getElem?.mpr ⟨2 * (p : ℕ),
          step_getElem?_leftChild nba
            (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) p⟩,
        ⟨acceptingRun nba w haccept (i + 1), hL⟩, hL,
        Or.inl (List.getElem?_eq_some_iff.mp (step_getElem?_leftChild nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) p)).2⟩
    · refine ⟨Or.inr hR, ?_⟩
      exact ⟨⟨rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i),
        ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank p : ℕ)⟩,
        List.mem_iff_getElem?.mpr ⟨2 * (p : ℕ) + 1,
          step_getElem?_rightChild nba
            (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) p⟩,
        ⟨acceptingRun nba w haccept (i + 1), hR⟩, hR,
        Or.inr (List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) p)).2⟩
  obtain ⟨h_or, ⟨e_star, he_star, hne_star, h_rho_star, h_slot⟩⟩ := h_lc_or_rc
  -- The survivor floor of the run's successor entry (h_gt): every
  -- pruned survivor of e*'s set carries rank > k.
  have h_gt : ∀ e' ∈ (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice,
      e'.s = e_star.s → k < e'.r :=
    k_never_red_survivor_gt nba σs w haccept ms0 hinit htrans k i
      (h_step3_4 (i + 1) (by omega)) h_hat_not e_star h_rho_star
  -- The RC-case rank constraint: if e* = RC(p) then rank p > k
  -- (else psi_survivor_rank_exact exhibits a survivor of e*'s set
  -- with pruned rank = rank p < k, contradicting h_gt).
  -- The RC-case rank constraint: e* = RC(p) → rank p > k.
  have h_rc_rank : e_star.s = rightChild nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i) →
      k < ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank p : ℕ) :=
    k_never_red_rc_rank nba σs w haccept ms0 hinit htrans k i hdom_eq
      e_star hne_star h_gt e_k h_empty j₀ hj₀s hj₀r hr_k p
  -- The absorber contradiction (k-never-red positional engine): if
  -- e_k's index exceeds e*'s index and every entry strictly between
  -- them is empty, then a survivor of e*'s set has pruned rank ≤ k
  -- (the held e* absorbs k into its trailing block), contradicting
  -- h_gt. Hence: either e_k precedes e*, or some entry strictly
  -- between them is nonempty.
  have h_absorb : ∀ (nE nK : ℕ),
      (hnE : nE < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).length) →
      (hnK : nK < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).length) →
      (hlt : nE < nK) →
      ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))[nE]'hnE
          = e_star) →
      ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))[nK]'hnK
          = e_k) →
      (∀ m, nE < m → m < nK →
        ∀ hm : m < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).length,
          ¬ (((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))[m]'hm).s.Nonempty)) →
      False :=
    k_never_red_absorb nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
      k e_star e_k hne_star h_empty hr_k h_gt
  -- The positional split (absorber-backed): either the rank-k
  -- position is left of p, or a nonempty entry sits strictly
  -- between e*'s slot and e_k's slot (else the absorber gives a
  -- survivor of e*'s set with pruned rank ≤ k, contradicting h_gt).
  have hlen_step : (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).length
      = 2 * (macroStateSeqσ nba σs ms0 w htrans i).comp.arity :=
    step_length nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
  -- The positional split (absorber-backed): either the rank-k
  -- position is left of p, or a nonempty entry sits strictly
  -- between e*'s slot and e_k's slot (else the absorber gives a
  -- survivor of e*'s set with pruned rank ≤ k, contradicting h_gt).
  have h_pos : j₀ < p ∨ ∃ m, 2 * (p : ℕ) < m ∧ m < 2 * (j₀ : ℕ) + 1 ∧
      ∃ (hm : m < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i)).length),
        ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))[m]'hm).s.Nonempty :=
    k_never_red_pos_split nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
      k e_star e_k j₀ p (acceptingRun nba w haccept (i + 1))
      hne_star h_empty hr_k hj₀s hj₀r h_gt h_rho_star h_or h2p h2p1 h_slot
  -- The positional fact mᵢ > k (case I): j₀ < p puts the rank-k
  -- position left of pos_i, hence off pos_i's rightward chain, so
  -- the k-cut's boundary rank is not k.
  have h_mi_gt : j₀ < p →
      k < kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
    intro hj0p
    have hge := h_step3_4 i hi
    have hne : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) ≠ k := by
      intro heq
      have hmem : k ∈ rankProfile
          (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i := by
        rw [show profileAtσ nba σs w haccept ms0 hinit htrans i
            = rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i from by
          unfold profileAtσ rankProfileOf
          rw [hidx_i]] at heq
        have hprne : (rankProfile
            (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i) ≠ [] := by
          have h := rankProfile_nonempty
            (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i
          intro hcon
          rw [hcon] at h
          simp at h
        exact kcutLast_eq_mem hprne heq
      obtain ⟨u, hu_rank, hu_ge⟩ :=
        rankProfile_mem_pos (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i k hmem
      have huj : u = j₀ :=
        (macroStateSeqσ nba σs ms0 w htrans i).comp.rank_injective
          (Fin.ext (by rw [hu_rank]; exact (hj₀r.symm.trans hr_k).symm))
      rw [huj] at hu_ge
      have hcontra : (j₀ : ℕ) < (j₀ : ℕ) := by omega
      exact absurd hcontra (Nat.lt_irrefl _)
    exact lt_of_le_of_ne hge (Ne.symm hne)
  have h_rc_i1 := run_containmentσ nba σs w haccept ms0 hinit htrans (i + 1)
  rw [RankTuple.Qt, Set.mem_iUnion] at h_rc_i1
  obtain ⟨pos_i1, h_rho_i1⟩ := h_rc_i1
  obtain ⟨e_s, he_s_mem, he_s_s⟩ :=
    nonempty_entry_survives_prune
      (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) e_star
      he_star hne_star
  have h_rho_e_s : (acceptingRun nba w haccept (i + 1)) ∈ e_s.s := by
    rw [he_s_s]; exact h_rho_star
  have h_ps_nodup : (((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).map (·.r)).Nodup
      :=
    step_ranks_nodup_gen nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
  have h_pr_nodup :
      ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.map (·.r)).Nodup
      :=
    prune_ranks_nodup _ h_ps_nodup
  -- the pruned slot of e_s (the canonical pruned-level run slot)
  obtain ⟨n_s, hn_s, hn_s_eq⟩ := List.mem_iff_getElem.mp he_s_mem
  -- Fact (2σ): the new component's rank at the run state's new
  -- slot pos_i1 (the MERGED slot of n_s, the pruned slot of e_s)
  -- is at most α~ − 1 where α~ := e_s's pruned rank: the group inf
  -- of e_s's group is > k (every member > k: <k members are C1
  -- singletons hence = n_s whose rank > k; rank-k members don't
  -- exist since k ∈ red), and k is missing from the merged ranks.
  have hne : 0 < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice.length := by
    have hlen := normalize_length (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice
    have := htrans i (macroStateSeqσ nba σs ms0 w htrans i)
    omega
  have h_arityσ : (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity =
      (normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne))).length := rfl
  have hM_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup
    (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
    (ranks_injective_of_map_nodup h_pr_nodup))
  -- every member of e_star's group has rank > k
  have hgrp_gt := k_never_red_grp_gt nba (macroStateSeqσ nba σs ms0 w htrans i).comp
    (w i) k σs hne hdom_eq h_hat_not e_star h_gt n_s hn_s
    ((congrArg PreEntry.s hn_s_eq).trans he_s_s)
  -- the merged rank of e_s's group is > k (it is a member's rank)
  have hu_s_val : (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ)
      = (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne).grp ⟨n_s, hn_s⟩
          :=
    mergeSlotOf_val _ ⟨n_s, hn_s⟩
  have hu_s_lt : (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ)
      < (normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne))).length := by
    rw [normalize_length]
    exact (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩).isLt
  have hk_lt_merged : k < (mergedEntry (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
      ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩⟩).r := by
    have hmem := mergedEntry_rank_mem (stepMergeSpec nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
      ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩⟩
    obtain ⟨i'', hi''grp, hi''r⟩ := hmem
    have hi''k := hgrp_gt i'' (by rw [hi''grp]; exact hu_s_val.symm)
    omega
  -- ρ(i + 1) is in the component's set at the merged slot of n_s
  have h_rho_pruned_ns : (acceptingRun nba w haccept (i + 1))
      ∈ ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_s]'hn_s).s := by
    rw [hn_s_eq, he_s_s]; exact h_rho_star
  have h_rho_merged := comp_sets_of_pruned_slotσ nba σs
    (macroStateSeqσ nba σs ms0 w htrans i) (w i)
    (htrans i (macroStateSeqσ nba σs ms0 w htrans i)) n_s hn_s
    (acceptingRun nba w haccept (i + 1)) h_rho_pruned_ns
  -- pos_i1 IS the merged slot of n_s (idxOf is unique)
  have hfin_eq := (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.idxOf_unique
    h_rho_merged h_rho_i1
  -- the new rank at pos_i1 ≤ α~ − 1 (α~ := e_s's pruned rank)
  -- The merged-image misses k (Fact 2σ, part 2).
  have hMk : k ∉ (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne)).map (·.r) :=
    k_never_red_merged_missing nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) k σs hne h_hat_not
  have h_dropσ : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ)
      ≤ ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_s]'hn_s).r - 1 :=
    k_never_red_dropσ nba σs w haccept ms0 hinit htrans k i hne n_s hn_s
      hu_s_lt hu_s_val hk_lt_merged hM_inj hMk pos_i1 hfin_eq
  have h_dist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.length)
      (hb : b < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.length),
          a ≠ b →
      ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice[a]'ha).r ≠
          ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice[b]'hb).r := by
    intro a b ha hb hab hcon
    have hpw :
        ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.map
        (·.r)).Pairwise (· ≠ ·) :=
      h_pr_nodup
    have hmap_len :
        ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.map
        (·.r)).length =
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.length := by simp
    have hget_a :
        ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.map
        (·.r))[a]'(by
        rw [hmap_len]; exact ha) =
        ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice[a]'ha).r := by
      simp only [List.getElem_map]
    have hget_b :
        ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.map
        (·.r))[b]'(by
        rw [hmap_len]; exact hb) =
        ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice[b]'hb).r := by
      simp only [List.getElem_map]
    have hlt : a < b ∨ b < a := by omega
    rcases hlt with hlt | hgt
    · have h := List.pairwise_iff_getElem.mp hpw a b
        (by rw [hmap_len]; exact ha) (by rw [hmap_len]; exact hb) hlt
      rw [hget_a, hget_b] at h
      exact absurd hcon h
    · have h := List.pairwise_iff_getElem.mp hpw b a
        (by rw [hmap_len]; exact hb) (by rw [hmap_len]; exact ha) hgt
      rw [hget_a, hget_b] at h
      exact absurd hcon.symm h
  -- Fact (3): mᵢ₊₁ ≤ new-rank(σ) — the boundary rank is at most
  -- the profile's last element, which is the rank at σ.
  have h_idx_i1 : (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.idxOf
      (acceptingRun nba w haccept (i + 1)) = some pos_i1 :=
    (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.idxOf_eq_some_of_mem h_rho_i1
  have h_at_i1 : profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)
      = rankProfile (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1 := by
    unfold profileAtσ rankProfileOf
    rw [h_idx_i1]
  have h_fact3 : kcutLast k
      (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1))
      ≤ ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ) := by
    rw [h_at_i1]
    exact kcutLast_le_of_forall_le _
      (rankProfile_elems_le (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1)
  -- The k-cut stability transfers to the boundary ranks: mᵢ = mᵢ₊₁.
  have h_meq : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)
      = kcutLast k
          (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)) := by
    have hs := hstable i hi
    rw [kcutLast, kcutLast, hs]
  -- Persistence route, ≥k exclusion: any c'-node strictly right of
  -- the new σ-node with rank ≤ mᵢ − 1 forces (via the landing
  -- engine) a chain node w with rank ≤ mᵢ − 1 onto the new σ-path;
  -- the boundary engine then excludes rank w ≥ k, so the landing
  -- witness has rank < k (the raw <k witness for the sub-case
  -- assembly below).
  have h_land_lt_k : ∀ v' : Fin
      (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity,
      ((pos_i1 : ℕ) < (v' : ℕ)) →
      ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank v' : ℕ)
        < kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) →
      ∃ z : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity,
        ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ)
          ∈ rankProfile
            (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1 ∧
        ((z : ℕ) ≤ (v' : ℕ)) ∧
        ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ) < k :=
    k_never_red_landing nba σs w haccept ms0 hinit htrans k i pos_i1
      h_at_i1 h_fact3 h_meq
  -- The rank-provenance endgame: B carries the boundary rank mᵢ;
  -- its pre-slice entry is RC(B) at slot 2B+1 with rank mᵢ.
  -- mᵢ lies on the old profile (the k-cut's last element).
  have h_mi_mem : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)
      ∈ kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
    rw [kcutLast]
    have hprne : profileAtσ nba σs w haccept ms0 hinit htrans i ≠ [] := by
      have h := rankProfile_nonempty
        (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i
      have hid : profileAtσ nba σs w haccept ms0 hinit htrans i
          = rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i := by
        unfold profileAtσ rankProfileOf
        rw [hidx_i]
      rw [hid]
      intro hcon
      rw [hcon] at h
      simp at h
    have hcne : kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i) ≠ [] :=
      kcut_ne_nil_of_ne_nil hprne
    cases hgl : (kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i)).getLast? with
    | none => exact (hcne (List.getLast?_eq_none_iff.mp hgl)).elim
    | some x =>
      exact List.mem_of_getLast? hgl
  have h_mi_prof : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)
      ∈ profileAtσ nba σs w haccept ms0 hinit htrans i :=
    kcut_subset_self _ _ _ h_mi_mem
  have h_at' : profileAtσ nba σs w haccept ms0 hinit htrans i
      = rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i := by
    unfold profileAtσ rankProfileOf
    rw [hidx_i]
  obtain ⟨B, hB_rank, hB_ge⟩ := rankProfile_mem_pos
    (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i _
    (by rw [← h_at']; exact h_mi_prof)
  -- the mᵢ-entry: slot 2B+1 of the pre-slice, rank mᵢ
  obtain ⟨hB_slot_lt, hB_entry⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) B)
  have hB_r : ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[2 * (B : ℕ) + 1]'hB_slot_lt).r
      = kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
    rw [hB_entry]; exact hB_rank
  -- restated drop bound with the canonical getElem proofs
  have hn_n : (pos_i1 : ℕ) < (normalize (mergeSlice (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))).length := by
    have h1 := pos_i1.isLt
    have h2 := h_arityσ
    omega
  have hrank_c : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ)
      = ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne)))[(pos_i1 : ℕ)]'hn_n).r := by
    have hnormbnd : (pos_i1 : ℕ) < (normalize (mergeSlice (prune (step nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
        (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))).length := by
      have h1 := pos_i1.isLt
      have h2 := h_arityσ
      omega
    have h1c := macroTransition_rank_eq_r nba (macroStateSeqσ nba σs ms0 w htrans i)
      (w i) σs (htrans i (macroStateSeqσ nba σs ms0 w htrans i)) (⟨(pos_i1 : ℕ), hnormbnd⟩)
    have h2c : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ)
        = ((macroTransition nba (macroStateSeqσ nba σs ms0 w htrans i) (w i) σs
          (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).comp.rank
          (⟨(pos_i1 : ℕ), hnormbnd⟩) : ℕ) := rfl
    have h3c : ((transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
        (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).get
        (⟨(pos_i1 : ℕ), hnormbnd⟩ : Fin (transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).length)).r
        = ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne)))[(pos_i1 : ℕ)]'hnormbnd).r := rfl
    exact h2c.trans (h1c.trans h3c)
  -- Case 2 (rank-provenance): the mᵢ-entry empty ∧ all entries
  -- strictly between e*'s slot and 2B+1 empty ⟹ α~ ≤ mᵢ ⟹ contra.
  have h_case2 := k_never_red_case2 nba σs w haccept ms0 hinit htrans k i
    pos_i1 n_s hn_s e_star hne_star h_rho_star hne h_rho_pruned_ns hgrp_gt
    B hB_slot_lt hB_r h_fact3 h_meq h_dropσ
  -- The residual (cases 1/3, rank-provenance): given a witness v′
  -- strictly right of e*'s pruned slot with rank < kcutLast,
  -- h_land_lt_k exhibits the <k landing z on the old path, and the
  -- assembly (E3/E6/E7 + the pruned-index→slot order bridge) kills.
  -- The residual kill (cases 1/3, rank-provenance): a witness v′
  -- strictly right of e*'s pruned slot with rank < kcutLast, whose
  -- pre-slice entry sits at slot t ≤ 2B+1, is impossible: the <k
  -- landing z on the new σ-path is the ψ-image of a <k OLD-CHAIN
  -- member j_z (rank-injective provenance via the cut-equality),
  -- which lies root-side of B (index > B), so z's slot
  -- σ(2 j_z+1) exceeds σ(t) = v′ — contradicting z ≤ v′.
  have h_res := k_never_red_res nba σs w haccept ms0 hinit htrans k i i₀ hi₀_pos
    hstable hdom_ev hfrozen_ev h_step3_4 hi
    pos_i pos_i1 n_s hn_s h_hat_not h_pr_nodup hne h_arityσ hM_inj hMk h_dist
    hu_s_val (congrArg Fin.val hfin_eq) h_at_i1 h_fact3 h_meq h_land_lt_k
    h_mi_prof B hB_rank hn_n hrank_c hpool_le hklt h_at'
    hB_slot_lt hB_r
  exact k_never_red_tail nba σs w haccept ms0 hinit htrans k i pos_i1 n_s hn_s
    e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star hne h_rho_pruned_ns h_gt
    B hB_slot_lt hB_r hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le
    h_slot h_case2 h_res

/-- **The k-never-red engine (thesis step 4, det:1518–1532), σ-general:**
    the σ mirror of `k_never_red` — the prune-level analysis is
    engine-agnostic; the run-side plumbing runs on `macroStateSeqσ`,
    `profileAtσ`, `run_containmentσ`, `run_succ_in_step_entryσ`, and the
    frozen surjectivity on `macroStateSeqσ_rank_density`. after stabilization, `k` can never be
    red.  (a) `k =
    poolSize` dies: every profile rank is `< poolSize = k`, so `kcutLast < k`,
    contradicting `h_step3_4`.  (b) `k < poolSize`: the rank-k entry `e_k =
    RC(j₀)` exists and is empty; the run state's successor entry `e*` survives
    with pruned rank `> k`, and the positional analysis (`j₀ < p`, or the
    between-slots absorber, or the ψ-slot transport) forces `mᵢ > k`, whose
    boundary rank then contradicts the k-cut stability. -/
lemma k_never_redσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i₀ : ℕ) (hi₀_pos : 1 ≤ i₀)
    (hstable : ∀ i ≥ i₀, profileEqk k
      (profileAtσ nba σs w haccept ms0 hinit htrans i)
      (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (hdom_ev : ∀ i ≥ i₀,
      k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).domRank)
    (hpool_ev : ∀ i ≥ i₀, k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize)
    (hfrozen_ev : ∀ i ≥ i₀ - 1, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice))
    (h_step3_4 : ∀ i ≥ i₀,
      k ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)) :
    ∀ i ≥ i₀,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k →
      k ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red →
      False := by
    intro i hi
    let ps_i := step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
    have hdom : k ≤ (prune ps_i).domRank := hdom_ev i hi
    intro hdom_eq hk_red
    -- (a) k = poolSize dies: every profile rank < poolSize = k, so
    --     kcutLast < k, contradicting h_step3_4.
    by_cases hkpool : k = (macroStateSeqσ nba σs ms0 w htrans i).poolSize
    · exfalso
      have h_rc_i := run_containmentσ nba σs w haccept ms0 hinit htrans i
      have h_pos_i : ∃ pos_i : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity,
          (macroStateSeqσ nba σs ms0 w htrans i).comp.idxOf (acceptingRun nba w haccept i)
            = some pos_i ∧
          acceptingRun nba w haccept i
            ∈ (macroStateSeqσ nba σs ms0 w htrans i).comp.sets pos_i := by
          rw [RankTuple.Qt, Set.mem_iUnion] at h_rc_i
          obtain ⟨pos_i, hpos_i⟩ := h_rc_i
          refine ⟨pos_i, ?_, hpos_i⟩
          have h : ∃ j : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity,
              acceptingRun nba w haccept i
                ∈ (macroStateSeqσ nba σs ms0 w htrans i).comp.sets j :=
            ⟨pos_i, hpos_i⟩
          change (if h : ∃ j : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity,
                acceptingRun nba w haccept i
                  ∈ (macroStateSeqσ nba σs ms0 w htrans i).comp.sets j
                then some (Classical.choose h) else none) = some pos_i
          rw [dite_eq_left h]
          apply congrArg
          exact (macroStateSeqσ nba σs ms0 w htrans i).comp.idxOf_unique
            (Classical.choose_spec h) hpos_i
      obtain ⟨pos_i, hidx_i, _⟩ := h_pos_i
      have h_at : profileAtσ nba σs w haccept ms0 hinit htrans i
          = rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp pos_i := by
        unfold profileAtσ rankProfileOf
        rw [hidx_i]
      have hlt : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) < k := by
        rw [h_at]
        exact rankProfile_kcutLast_lt_of_rank_lt pos_i
          (by rw [hkpool]; exact Fin.isLt _)
      have h34 := h_step3_4 i hi
      omega
    · -- (b) k < poolSize: the full positional analysis of the thesis step-4
      -- engine; extracted as `k_never_redσ_lt_pool`.
      exact k_never_redσ_lt_pool nba σs w haccept ms0 hinit htrans k i₀ hi₀_pos
        hstable hdom_ev hpool_ev hfrozen_ev h_step3_4 i hi hdom_eq hk_red hkpool



end LeanNbadet.Determinize.Soundness
