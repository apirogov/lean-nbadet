/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileMonoReloc.RightChild

/-!
# Relocate-aware parent-profile seams

Slice-abstract and relocate-aware parent-profile monotonicity seams: the
all-`≥k` parent-profile seam and the parent-chain gap seam for the modular
profile analysis at the global rank scale.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*} {σ : ModularSetup Q} [Fintype Q]

/-- **Survivor slot witness (generic `PreSlice` port):** a nonempty entry `e'`
    in the pruned slice carrying `ps[i]`'s set yields a display slot `z ≥ u`, at
    the slot-map image of `i`, with `c₁.rank z ≤ e'.r`.  Abstract-`ps` form of
    the base `survivor_slot_witness_ω` (no `step`/`prune`-specific input except
    the pairwise-disjointness supplied by `hdisj`). -/
lemma survivor_slot_witness_ps {Q : Type*} [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (ps : PreSlice Q) (k : ℕ) {poolSizeN : ℕ} (c₁ : RankTuple Q poolSizeN)
    (u : Fin c₁.arity) (i : ℕ)
    (ωs : SlotMap (prune ps).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune ps).slice.length → ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune ps).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune ps).slice[m]'hm).r)
    (hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (hi : i < ps.length) (hne_i : (ps[i]'hi).s.Nonempty)
    (hu_le : u.val ≤ ωs.ω ((ps.take i).filter (·.s.Nonempty)).length)
    (e' : PreEntry Q)
    (he'mem : e' ∈ (prune ps).slice)
    (he's : e'.s = (ps[i]'hi).s) :
    ∃ z : Fin c₁.arity, u.val ≤ z.val ∧
      z.val = ωs.ω ((ps.take i).filter (·.s.Nonempty)).length ∧
      (c₁.rank z : ℕ) ≤ e'.r := by
  obtain ⟨a, ha, ha_s, ha_count⟩ := prune_slice_getElem_of_nonempty ps i hi hne_i
  obtain ⟨m, hm, hme'⟩ := List.mem_iff_getElem.mp he'mem
  have hsame : ((prune ps).slice[m]'hm).s = ((prune ps).slice[a]'ha).s := by
    rw [hme', he's, ha_s]
  have hma : m = a := prune_slice_set_injective ps hdisj m a hm ha hsame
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

/-- **All-`≥k` parent-profile seam, slice-abstract form.**  If every rank of
    `rankProfile c parent_p` is `≥ k` and `c.rank p ≥ k`, then a slot-mapped
    child profile below `c₁` is `profileLEk`-dominated by
    `rankProfile c parent_p ++ [c.rank p]`.  The only geometry input is the
    relocated pre-slice together with its odd (right-child) entry equation, so
    both the base pipeline and the setup-generic heuristic family reuse it. -/
lemma parentProfileAllGeOfSlice {poolSize poolSizeN : ℕ}
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (nba : NA.Buchi Q Symbol) {c : MComponent Q poolSize} {x : Symbol} {wi : Set Q}
    {ps : PreSlice Q} {k : ℕ} {c₁ : RankTuple Q poolSizeN}
    {p parent_p : Fin c.arity} {u : Fin c₁.arity} {J : ℕ}
    (harity : ps.length = c.arity * 2 + 1)
    (hdisj_ps : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (hentry : ∀ (j₀ : Fin c.arity) (h : 2 * (j₀ : ℕ) + 1 < ps.length),
      (ps[2 * (j₀ : ℕ) + 1]'h)
        = (⟨MComponent.rightChild nba c j₀ x \ wi, (c.rank j₀ : ℕ)⟩ : PreEntry Q))
    (ωs : SlotMap (prune ps).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune ps).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune ps).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune ps).slice[m]'hm).r)
    (hpar_p : (c.parent p = some parent_p))
    (hall_ge : ∀ x ∈ RankTuple.rankProfile c.toRankTuple parent_p, k ≤ x)
    (hge : k ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = ωs.ω ((ps.take J).filter (·.s.Nonempty)).length)
    (hJ : J < ps.length)
    (hJne : (ps[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J) (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile c.toRankTuple parent_p ++ [(c.rank p : ℕ)]) := by
  classical
  have hp_lt_q : (p : ℕ) < (parent_p : ℕ) :=
    RankTuple.parent_right_of (c := c.toRankTuple) hpar_p
  obtain ⟨r₀, tR, j₀, hrp_old, hj₀_ge, hr₀_eq, hbound_old⟩ :=
    RankTuple.rankProfile_head_le c.toRankTuple parent_p
  obtain ⟨h₁, tN, j₁N, hrp_new, hj₁N, hj₁N_eq, hbound_new⟩ :=
    RankTuple.rankProfile_head_le c₁ u
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    fun j₁ j₂ hle _ => filter_nonempty_position_mono ps j₁ j₂ hle
  have hj021 : 2 * (j₀ : ℕ) + 1 < ps.length := by rw [harity]; omega
  have hrj0 : (ps[2 * (j₀ : ℕ) + 1]'hj021).r = (c.rank j₀ : ℕ) := by
    rw [hentry j₀ hj021]
  have h₁_le : h₁ ≤ r₀ := by
    by_cases hne_j0 : (ps[2 * (j₀ : ℕ) + 1]'hj021).s.Nonempty
    · obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps (ps[2 * (j₀ : ℕ) + 1]'hj021)
          (List.getElem_mem _) hne_j0
      have he's' : e'.s = (ps[2 * (j₀ : ℕ) + 1]'hj021).s := he's
      obtain ⟨z, hzu, _, hzle⟩ := survivor_slot_witness_ps ps k c₁ u (2 * (j₀ : ℕ) + 1)
        ωs hω_lt D hD_len hrk hD_le hdisj_ps hj021 hne_j0
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J (2 * (j₀ : ℕ) + 1) (by omega) hj021))
        e' he'mem he's'
      have hb := hbound_new z hzu
      omega
    · obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (2 * (j₀ : ℕ) + 1) (by omega) hj021 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (2 * (j₀ : ℕ) + 1)
          (ps[iM]'hiM_len : PreEntry Q) (ps[2 * (j₀ : ℕ) + 1]'hj021)
          (List.getElem?_eq_getElem hiM_len) (List.getElem?_eq_getElem hj021)
          (by omega) hwin_empty hxs_get hne_j0
      obtain ⟨z, hzu, _, hzle⟩ := survivor_slot_witness_ps ps k c₁ u iM
        ωs hω_lt D hD_len hrk hD_le hdisj_ps hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hb := hbound_new z hzu
      omega
  have hall_p : ∀ x ∈ (RankTuple.rankProfile c.toRankTuple parent_p
      ++ [(c.rank p : ℕ)]), k ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hall_ge x hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact hge
  have hL_old : (RankTuple.rankProfile c.toRankTuple parent_p
      ++ [(c.rank p : ℕ)]) = r₀ :: (tR ++ [(c.rank p : ℕ)]) := by
    rw [hrp_old, List.cons_append]
  have hcut_old : kcut k (RankTuple.rankProfile c.toRankTuple parent_p
      ++ [(c.rank p : ℕ)]) = [r₀] := by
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

/-- **All-`≥k` parent-profile seam (`parent` profile all `≥ k`), modular port.**  If every
    rank in `rankProfile c parent_p` is `≥ k` and `c.rank p ≥ k`, then
    `profileLEk k (RankTuple.rankProfile c₁ u) (rankProfile c parent_p ++ [c.rank p])`.
    This is the relocate-aware port of the all-`≥k` parent-profile seam. -/
lemma parentProfileAllGeMod {poolSizeN : ℕ}
    (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ)
    (c₁ : RankTuple Q poolSizeN)
    (p parent_p : Fin (s.comps i).arity) (u : Fin c₁.arity) (J : ℕ)
    (ωs : SlotMap (prune ((mReloc nba s x).comps i).toPreSlice).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[m]'hm).r)
    (hpar_p : ((s.comps i).parent p = some parent_p))
    (hall_ge : ∀ x ∈ RankTuple.rankProfile (s.comps i).toRankTuple parent_p, k ≤ x)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (hslot_ω : u.val = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take J).filter
      (·.s.Nonempty)).length)
    (hJ : J < ((mReloc nba s x).comps i).toPreSlice.length)
    (hJne : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J) (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]) := by
  have harity : ((mReloc nba s x).comps i).toPreSlice.length = (s.comps i).arity * 2 + 1 := by
    rw [MComponent.toPreSlice_length]; rfl
  have hdisj_ps : ((mReloc nba s x).comps i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  let := dec
  refine parentProfileAllGeOfSlice nba (c := (s.comps i)) (x := x)
    (wi := Relocate.Wi σ (mStep nba s x).comps i) (ps := ((mReloc nba s x).comps i).toPreSlice)
    (k := k) (c₁ := c₁) (p := p) (parent_p := parent_p) (u := u) (J := J)
    harity hdisj_ps ?_ ωs ?_ D hD_len hrk ?_ hpar_p hall_ge hge hslot_ω hJ hJne hJp₁ hJp₂
  · intro j₀ hj
    have hpos : 1 + 2 * (j₀ : ℕ) < ((mReloc nba s x).comps i).arity := by
      rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]
      omega
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      relocated_entry_rightChild nba s x i j₀ hpos
  · intro m hm
    exact hω_lt m hm
  · intro m hm
    exact hD_le m hm

/-- **RC survivor exact rank at its filter-count (modular):** for a `< k`
    position `m`, the pruned entry at `#(nonempty in take (2m+1))` carries
    exactly the rank `(s.comps i).rank m`. -/
lemma mergedRightChildFinalCompSlot_rc_survivor_rank_at_count (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (m : Fin (s.comps i).arity) (hmk : ((s.comps i).rank m : ℕ) < k) :
    ∃ (hm : (List.filter (fun e => e.s.Nonempty)
        (List.take (1 + 2 * (m : ℕ)) (((mReloc nba s x).comps i).toPreSlice))).length
        < (pruneTuple nba s x dec i).slice.length),
      ((pruneTuple nba s x dec i).slice.get
        ⟨(List.filter (fun e => e.s.Nonempty)
          (List.take (1 + 2 * (m : ℕ)) (((mReloc nba s x).comps i).toPreSlice))).length, hm⟩).r
        = ((s.comps i).rank m : ℕ) := by
  classical
  have hne := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom m hmk
  obtain ⟨e', he'mem, he's, he'r⟩ := pruneTuple_rc_survivor_rank nba s x dec i k kdom m hmk hne
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp he'mem
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hpos : 1 + 2 * (m : ℕ) < ((mReloc nba s x).comps i).arity := by
    rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]; omega
  have hlen : 1 + 2 * (m : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[1 + 2 * (m : ℕ)]'hlen).s
      = MComponent.rightChild nba (s.comps i) m x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i m hpos
  have hne' : (ps[1 + 2 * (m : ℕ)]'hlen).s.Nonempty := by rw [hset]; exact hne
  have ha_s : ((pruneTuple nba s x dec i).slice[a]'ha).s = (ps[1 + 2 * (m : ℕ)]'hlen).s := by
    rw [hae, he's, hset]
  have hcnt : a = ((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps (toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i))
      (1 + 2 * (m : ℕ)) hlen hne' a ha ha_s
  have hcnt' : a = (List.filter (fun e => e.s.Nonempty)
      (List.take (1 + 2 * (m : ℕ)) (((mReloc nba s x).comps i).toPreSlice))).length := hcnt
  refine ⟨hcnt' ▸ ha, ?_⟩
  have hFin : (⟨(List.filter (fun e => e.s.Nonempty)
        (List.take (1 + 2 * (m : ℕ)) (((mReloc nba s x).comps i).toPreSlice))).length,
        hcnt' ▸ ha⟩ : Fin (pruneTuple nba s x dec i).slice.length) = ⟨a, ha⟩ := Fin.ext hcnt'.symm
  rw [hFin, List.get_eq_getElem, hae]
  exact he'r
private lemma parentProfileGapOfSliceExclC1 {poolSize poolSizeN : ℕ}
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {c : MComponent Q poolSize}
    {ps : PreSlice Q} {k : ℕ} {c₁ : RankTuple Q poolSizeN}
    (harity : ps.length = c.arity * 2 + 1)
    (hanchor : ∀ (m : Fin c.arity), (c.rank m : ℕ) < k →
      ∃ (h : ((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length
          < (prune ps).slice.length),
        ((prune ps).slice.get
          ⟨((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length, h⟩).r
          = (c.rank m : ℕ))
    (p parent_p t₀ : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
    (ψ : Fin c.arity → Fin c₁.arity)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune ps).slice.length)
      (hb : b < (prune ps).slice.length), a ≠ b →
      ((prune ps).slice[a]'ha).r
        ≠ ((prune ps).slice[b]'hb).r)
    (ωs : SlotMap (prune ps).slice k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune ps).slice.length),
      ((prune ps).slice[z]'hz).r < k →
      (∃ m : Fin c.arity,
        ((prune ps).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune ps).slice[z]'hz).r)
    (hpar_p : c.parent p = some parent_p)
    (hq_ge : k ≤ (c.rank parent_p : ℕ))
    (ht₀_k : (c.rank t₀ : ℕ) < k)
    (hexcl_t₀ : ∀ m : Fin c.arity, (parent_p : ℕ) < (m : ℕ) → (m : ℕ) < (t₀ : ℕ) →
      k ≤ (c.rank m : ℕ))
    (hge : k ≤ (c.rank p : ℕ))
    (hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune ps).slice.length),
        ωs.ω l = (j' : ℕ) ∧
        ((prune ps).slice.get ⟨l, hl⟩).r < k)
    (hslot_ω : u.val = ωs.ω
      ((ps.take J).filter (·.s.Nonempty)).length)
    (hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = ωs.ω
        ((ps.take (1 + 2 * (j':ℕ))).filter
          (·.s.Nonempty)).length)
    (hJ : J < ps.length)
    (hJp₁ : 2 * (p : ℕ) ≤ J) :
    ∀ j' : Fin c₁.arity, (u : ℕ) < (j':ℕ) →
      (j':ℕ) < (ψ t₀ : ℕ) → k ≤ (c₁.rank j' : ℕ) := by
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    fun j₁ j₂ hle _ => filter_nonempty_position_mono ps j₁ j₂ hle
  have hq21 : 1 + 2 * (t₀ : ℕ) < ps.length := by
    rw [harity]; omega
  have hψt0_sigma : (ψ t₀).val =
      ωs.ω ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length :=
    hψ_img t₀ ht₀_k
  obtain ⟨hct₀, ht₀rank⟩ :=
    hanchor t₀ ht₀_k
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
  have hlt₀ : l < ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length := by
    by_contra hge'
    have h1 := ωs.mono ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length l
      (Nat.le_of_not_lt hge')
    rw [← hψt0_sigma, hl_img] at h1
    omega
  -- classify l: its pruned rank < k is some component m's rank, or fresh
  rcases hclassify l hl_len hl_r with ⟨m, hm_rk⟩ | hfresh
  · have hm_lt_k : (c.rank m : ℕ) < k := by rw [← hm_rk]; exact hl_r
    -- the survivor of RC(m) sits at σ(2m + 1) with exactly rank m
    have hm21 : 1 + 2 * (m : ℕ) < ps.length := by
      rw [harity]; omega
    obtain ⟨hmm, hmrank⟩ :=
      hanchor m hm_lt_k
    have hlm : l = ((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length := by
      by_contra hne
      exact h_inj l ((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length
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
      have h1 := ωs.mono ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length l
        (by rw [hlm]; exact hcount_mono (1 + 2 * (t₀ : ℕ)) (1 + 2 * (m : ℕ)) (by omega) hm21)
      rw [← hψt0_sigma, hl_img] at h1
      omega
    -- m > p: else l ≤ σ(J) and monotonicity flips the order
    have h_m_gt_p : (p : ℕ) < (m : ℕ) := by
      by_contra hle
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
      · exfalso
        have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
          (by rw [hlm]; exact hcount_mono (1 + 2 * (m : ℕ)) J (by omega) hJ)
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
    · have hrk_p_le_m := RankTuple.parent_interval c.toRankTuple hpar_p
        (k := m) (by omega) (by omega)
      omega
    · have hexcl' := hexcl_t₀ m (by omega) (by omega)
      omega
  · -- fresh: the slot's pruned rank ≥ poolSize > rank p ≥ k — contra
    have hfresh' : poolSize ≤ ((prune ps).slice.get ⟨l, hl_len⟩).r :=
      hfresh
    have h1 : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
    have hthis : poolSize < (c.rank p : ℕ) :=
      lt_of_le_of_lt hfresh' (lt_of_lt_of_le hl_r hge)
    exact absurd hthis (not_lt.mpr (le_of_lt h1))

private lemma parentProfileGapOfSliceCrux {poolSize poolSizeN : ℕ}
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {c : MComponent Q poolSize} {ps : PreSlice Q} {k : ℕ} {c₁ : RankTuple Q poolSizeN}
    (harity : ps.length = c.arity * 2 + 1)
    (hentry_rank : ∀ (j₀ : Fin c.arity) (h : 1 + 2 * (j₀ : ℕ) < ps.length),
      (ps[1 + 2 * (j₀ : ℕ)]'h).r = (c.rank j₀ : ℕ))
    (child t₀ : Fin c.arity) (u : Fin c₁.arity) (J b : ℕ)
    (hchild_lt : (child : ℕ) < (t₀ : ℕ))
    (hJ_lt : J < 1 + 2 * (child : ℕ))
    (ψ : Fin c.arity → Fin c₁.arity)
    (ωs : SlotMap (prune ps).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune ps).slice.length → ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune ps).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune ps).slice[m]'hm).r)
    (hdisj_ps : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (hψt0_sigma : (ψ t₀).val =
      ωs.ω ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length)
    (hct₀ : ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length
      < (prune ps).slice.length)
    (ht₀rank : ((prune ps).slice.get
      ⟨((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length, hct₀⟩).r
        = (c.rank t₀ : ℕ))
    (ht₀_k : (c.rank t₀ : ℕ) < k)
    (hslot_ω : u.val = ωs.ω ((ps.take J).filter (·.s.Nonempty)).length)
    (hJ : J < ps.length) (hJne : (ps[J]'hJ).s.Nonempty)
    (hexcl_c1 : ∀ j' : Fin c₁.arity, (u : ℕ) < (j':ℕ) →
      (j':ℕ) < (ψ t₀ : ℕ) → k ≤ (c₁.rank j' : ℕ))
    (hb_mem : b ∈ RankTuple.rankProfile c₁ u)
    (hhead_bound : ∀ z' : Fin c₁.arity, (u : ℕ) ≤ (z' : ℕ) →
      (z' : ℕ) < (ψ t₀ : ℕ) → k ≤ (c₁.rank z' : ℕ) →
      b ≤ (c₁.rank z' : ℕ)) :
    b ≤ (c.rank child : ℕ) := by
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    fun j₁ j₂ hle _ => filter_nonempty_position_mono ps j₁ j₂ hle
  have hq21 : 1 + 2 * (t₀ : ℕ) < ps.length := by
    rw [harity]; omega
  have hc21 : 1 + 2 * (child : ℕ) < ps.length := by
    rw [harity]; omega
  have hmem_child : (ps[1 + 2 * (child : ℕ)]'hc21) ∈ ps := List.getElem_mem hc21
  have hrj_child : (ps[1 + 2 * (child : ℕ)]'hc21).r = (c.rank child : ℕ) :=
    hentry_rank child hc21
  by_cases hne_rcc : (ps[1 + 2 * (child : ℕ)]'hc21).s.Nonempty
  · -- RC(child) survives on its own
    obtain ⟨e', he'mem, he's, he'r⟩ :=
      nonempty_entry_survives_prune_rank_le ps
        (ps[1 + 2 * (child : ℕ)]'hc21) hmem_child hne_rcc
    have hσlt : ωs.ω ((ps.take (1 + 2 * (child : ℕ))).filter (·.s.Nonempty)).length
        < (ψ t₀ : ℕ) := by
      rw [hψt0_sigma]
      obtain ⟨ha, haa, -, hacnt⟩ :=
        prune_slice_getElem_of_nonempty ps (1 + 2 * (child : ℕ)) hc21 hne_rcc
      have hcc : ((ps.take (1 + 2 * (child : ℕ))).filter (·.s.Nonempty)).length
          < (prune ps).slice.length := hacnt ▸ haa
      exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩
        (filter_nonempty_position_lt ps (1 + 2 * (child : ℕ)) (1 + 2 * (t₀ : ℕ))
          hc21 hq21 (by omega) hne_rcc)
        (lt_of_eq_of_lt ht₀rank ht₀_k)
    obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ps ps k c₁
      u (1 + 2 * (child : ℕ)) ωs hω_lt D hD_len hrk hD_le hdisj_ps
      hc21 hne_rcc
      (by rw [hslot_ω]
          exact ωs.mono _ _
            (hcount_mono J (1 + 2 * (child : ℕ)) (by omega) hc21))
      e' he'mem he's
    have hzlt : (z : ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσlt
    rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
    · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
      omega
    · -- z = u: b ≤ c₁.rank u = c₁.rank z ≤ e'.r ≤ rank child
      have hzeq' : z = u := Fin.ext hzeq.symm
      rw [hzeq'] at hzle
      have hb_u : b ≤ (c₁.rank u : ℕ) :=
        RankTuple.rankProfile_elems_le c₁ u b hb_mem
      omega
  · -- RC(child) is empty: the nearest survivor absorbs it
    -- (packaged `last_nonempty_before` idiom)
    obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
      last_nonempty_before ps J (1 + 2 * (child : ℕ))
        (by omega) hc21 hJ hJne
    obtain ⟨e', he'mem, he's, he'r⟩ :=
      prune_absorb_empty_rank_le ps iM (1 + 2 * (child : ℕ))
        (ps[iM]'hiM_len : PreEntry Q)
        (ps[1 + 2 * (child : ℕ)]'hc21)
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
      have hmono2 := hcount_mono (iM + 1) (1 + 2 * (t₀ : ℕ)) (by omega) hq21
      have hbcM : ((ps.take iM).filter (·.s.Nonempty)).length
          < ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length := by omega
      exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩ hbcM
        (lt_of_eq_of_lt ht₀rank ht₀_k)
    obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ps ps k c₁
      u iM ωs hω_lt D hD_len hrk hD_le hdisj_ps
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
      have hb_u : b ≤ (c₁.rank u : ℕ) :=
        RankTuple.rankProfile_elems_le c₁ u b hb_mem
      omega

/-- **Parent-chain gap seam, slice-abstract form.**  If the parent chain descends
    below `k` through an interval of `≥ k` ranks, then the child profile is
    `profileLEk`-dominated.  The only pipeline inputs are the relocated
    pre-slice (`arity` and pairwise disjointness) and the right-child survivor
    rank at each odd filter-count, so the base pipeline and the setup-generic
    heuristic family share one proof. -/
lemma parentProfileGapOfSlice {poolSize poolSizeN : ℕ}
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (nba : NA.Buchi Q Symbol) {c : MComponent Q poolSize} {x : Symbol} {wi : Set Q}
    {ps : PreSlice Q} {k : ℕ} {c₁ : RankTuple Q poolSizeN}
    (harity : ps.length = c.arity * 2 + 1)
    (hdisj_ps : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (hentry : ∀ (j₀ : Fin c.arity) (h : 1 + 2 * (j₀ : ℕ) < ps.length),
      (ps[1 + 2 * (j₀ : ℕ)]'h)
        = (⟨MComponent.rightChild nba c j₀ x \ wi, (c.rank j₀ : ℕ)⟩ : PreEntry Q))
    (hanchor : ∀ (m : Fin c.arity), (c.rank m : ℕ) < k →
      ∃ (h : ((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length
          < (prune ps).slice.length),
        ((prune ps).slice.get
          ⟨((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length, h⟩).r
          = (c.rank m : ℕ))
    (p parent_p t₀ child : Fin c.arity)
    (u : Fin c₁.arity) (J : ℕ)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune ps).slice.length)
      (hb : b < (prune ps).slice.length), a ≠ b →
      ((prune ps).slice[a]'ha).r
        ≠ ((prune ps).slice[b]'hb).r)
    (ωs : SlotMap (prune ps).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune ps).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune ps).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune ps).slice[m]'hm).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune ps).slice.length),
      ((prune ps).slice[z]'hz).r < k →
      (∃ m : Fin c.arity,
        ((prune ps).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune ps).slice[z]'hz).r)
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
      RankTuple.rankProfile c.toRankTuple parent_p
        = RankTuple.rankProfile c.toRankTuple child ++ rest)
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune ps).slice.length),
        ωs.ω l = (j' : ℕ) ∧
        ((prune ps).slice.get ⟨l, hl⟩).r < k)
    (hslot_ω : u.val = ωs.ω
      ((ps.take J).filter (·.s.Nonempty)).length)
    (hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = ωs.ω
        ((ps.take (1 + 2 * (j':ℕ))).filter
          (·.s.Nonempty)).length)
    (hJ : J < ps.length)
    (hJne : (ps[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile c.toRankTuple parent_p ++ [(c.rank p : ℕ)]) := by
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    fun j₁ j₂ hle _ => filter_nonempty_position_mono ps j₁ j₂ hle
  -- (α) the RC(t₀) survivor anchor: the pruned entry at σ(2t₀ + 1) has rank t₀
  have hq21 : 1 + 2 * (t₀ : ℕ) < ps.length := by
    rw [harity]; omega
  have hψt0_sigma : (ψ t₀).val =
      ωs.ω ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length :=
    hψ_img t₀ ht₀_k
  obtain ⟨hct₀, ht₀rank⟩ :=
    hanchor t₀ ht₀_k
  -- (γ) position order: u < ψ t₀ (right-anchored strictness at the anchor)
  have h_p_lt_t0 : (p : ℕ) < (t₀ : ℕ) :=
    Nat.lt_of_lt_of_le (RankTuple.parent_right_of c.toRankTuple hpar_p) ht₀_ge
  obtain ⟨haJ, haJ_len, -, haJ_count⟩ :=
    prune_slice_getElem_of_nonempty ps J hJ hJne
  have huJ_len : ((ps.take J).filter (·.s.Nonempty)).length
      < (prune ps).slice.length := haJ_count ▸ haJ_len
  have hu_lt_ψt0 : u.val < (ψ t₀).val := by
    rw [hslot_ω, hψt0_sigma]
    exact ωs.noskip_at ⟨_, huJ_len⟩ ⟨_, hct₀⟩
      (filter_nonempty_position_lt ps J (1 + 2 * (t₀ : ℕ)) hJ hq21 (by omega) hJne)
      (lt_of_eq_of_lt ht₀rank ht₀_k)
  have hu_lt_ψt0' : (u : ℕ) < (ψ t₀ : ℕ) := hu_lt_ψt0
  -- (δ)+(ζ) c₁-side exclusion: every slot in (u, ψ t₀) has rank ≥ k —
  -- via the pipeline prelude (a <k slot has a <k pruned position in the
  -- slot map's image) and the shared classify/pinning core
  have hexcl_c1 : ∀ j' : Fin c₁.arity, (u : ℕ) < (j':ℕ) →
      (j':ℕ) < (ψ t₀ : ℕ) → k ≤ (c₁.rank j' : ℕ) :=
    parentProfileGapOfSliceExclC1 harity hanchor p parent_p t₀ u J ψ h_inj ωs
      hclassify hpar_p hq_ge ht₀_k hexcl_t₀ hge hpre_lt_k hslot_ω hψ_img hJ hJp₁
  -- (η) old side: parent_p's chain down to t₀; child lies on the chain
  obtain ⟨tail₀, hsplit₀, htail₀_k⟩ :=
    RankTuple.chain_split_of_bounded_candidate c.toRankTuple k parent_p t₀
      hq_ge ht₀_k ht₀_ge
      hexcl_t₀
  obtain ⟨rest₀, hchain_child⟩ := hchild_chain
  have hrp_child : RankTuple.rankProfile c.toRankTuple child
      = RankTuple.rankProfile c.toRankTuple t₀ ++ [(c.rank child : ℕ)] :=
    RankTuple.rankProfile_cons_parent c.toRankTuple hchild_par
  have hA0_lt : ∀ x ∈ RankTuple.rankProfile c.toRankTuple t₀, x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le c.toRankTuple t₀ x hx
    omega
  have hcut_old : kcut k (RankTuple.rankProfile c.toRankTuple parent_p
      ++ [(c.rank p : ℕ)])
      = RankTuple.rankProfile c.toRankTuple t₀ ++ [(c.rank child : ℕ)] := by
    have h1 : RankTuple.rankProfile c.toRankTuple parent_p ++ [(c.rank p : ℕ)]
        = RankTuple.rankProfile c.toRankTuple t₀ ++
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
    RankTuple.chain_split_head_le c₁ k u (ψ t₀) hge₁ hc1_t0_lt hu_lt_ψt0'
      hexcl_c1
  have hA1_lt : ∀ x ∈ RankTuple.rankProfile c₁ (ψ t₀), x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le c₁ (ψ t₀) x hx
    omega
  have hcut_new : kcut k (RankTuple.rankProfile c₁ u)
      = RankTuple.rankProfile c₁ (ψ t₀) ++ [b] := by
    rw [hsplitN]
    exact kcut_append_ge_cons tailN hA1_lt hb_k
  -- (ι) the <k prefixes correspond (cross-component chain at t₀)
  have h_chain_t0 : profileLEk k (RankTuple.rankProfile c₁ (ψ t₀))
      (RankTuple.rankProfile c.toRankTuple t₀) :=
    RankTuple.cross_component_profileLEk_chain c.toRankTuple c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays
      k t₀ ht₀_k
  have hkcX : kcut k (RankTuple.rankProfile c₁ (ψ t₀))
      = RankTuple.rankProfile c₁ (ψ t₀) := kcut_of_all_lt hA1_lt
  have hkcY : kcut k (RankTuple.rankProfile c.toRankTuple t₀)
      = RankTuple.rankProfile c.toRankTuple t₀ :=
    kcut_of_all_lt hA0_lt
  have hkc_chain : profileLT (RankTuple.rankProfile c₁ (ψ t₀))
      (RankTuple.rankProfile c.toRankTuple t₀) ∨
      RankTuple.rankProfile c₁ (ψ t₀) = RankTuple.rankProfile c.toRankTuple t₀ := by
    have h2' := h_chain_t0
    simp only [profileLEk, hkcX, hkcY] at h2'
    exact h2'
  -- (κ) the boundary crux: b ≤ rank child, via the survivor slot of
  -- the RC(child) step entry (its own survivor if nonempty, else the
  -- nearest absorber to its left, per prune_absorb_empty_rank_le)
  have hp_lt_child : (p : ℕ) < (child : ℕ) :=
    lt_of_lt_of_le (RankTuple.parent_right_of c.toRankTuple hpar_p) hchild_ge
  have hJ_lt : J < 1 + 2 * (child : ℕ) := by omega
  have hb_mem : b ∈ RankTuple.rankProfile c₁ u := by
    rw [hsplitN]; simp
  have hcrux : b ≤ (c.rank child : ℕ) :=
    parentProfileGapOfSliceCrux harity
      (fun j₀ h => congrArg PreEntry.r (hentry j₀ h))
      child t₀ u J b hchild_lt hJ_lt ψ ωs hω_lt D hD_len hrk hD_le hdisj_ps
      hψt0_sigma hct₀ ht₀rank ht₀_k hslot_ω hJ hJne hexcl_c1 hb_mem hhead_bound
  -- (λ) finish: compare the decomposed k-cuts
  simp only [profileLEk]
  rw [hcut_new, hcut_old]
  exact profileLT_append_boundaries hA1_lt hA0_lt hb_k hchild_k hkc_chain
    hcrux

/-- **Parent-chain gap seam (`parent` chain descends below `k`), modular port.**
    This is the relocate-aware port (uses
    `relocated_entry_rightChild`, `survivor_slot_witness_ps`,
    `mergedRightChildFinalCompSlot_rc_survivor_rank_at_count`; the chain/kcut core is generic). -/
lemma parentProfileGapMod {poolSizeN : ℕ}
    (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ)
    (c₁ : RankTuple Q poolSizeN)
    (p parent_p t₀ child : Fin (s.comps i).arity)
    (u : Fin c₁.arity) (J : ℕ)
    (kdom : k ≤ (prune (((mReloc nba s x).comps i).toPreSlice)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length)
      (hb : b < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length), a ≠ b →
      ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[a]'ha).r
        ≠ ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[b]'hb).r)
    (ωs : SlotMap (prune (((mReloc nba s x).comps i).toPreSlice)).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[m]'hm).r)
    (ψ : Fin (s.comps i).arity → Fin c₁.arity)
    (hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ ((s.comps i).rank j : ℕ))
    (hψ_parent : ∀ j, ((s.comps i).rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ ((s.comps i).parent j))
    (h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q : Fin (s.comps i).arity, (s.comps i).parent j = some q → ((s.comps i).rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length),
      ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[z]'hz).r < k →
      (∃ m : Fin (s.comps i).arity,
        ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[z]'hz).r = ((s.comps i).rank m : ℕ))
        ∨ s.poolSize ≤ ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[z]'hz).r)
    (hpar_p : (s.comps i).parent p = some parent_p)
    (hq_ge : k ≤ ((s.comps i).rank parent_p : ℕ))
    (ht₀_ge : (parent_p : ℕ) ≤ (t₀ : ℕ))
    (ht₀_k : ((s.comps i).rank t₀ : ℕ) < k)
    (hexcl_t₀ : ∀ m : Fin (s.comps i).arity, (parent_p : ℕ) < (m : ℕ) → (m : ℕ) < (t₀ : ℕ) →
      k ≤ ((s.comps i).rank m : ℕ))
    (hchild_ge : (parent_p : ℕ) ≤ (child : ℕ))
    (hchild_lt : (child : ℕ) < (t₀ : ℕ))
    (hchild_par : (s.comps i).parent child = some t₀)
    (hchild_k : k ≤ ((s.comps i).rank child : ℕ))
    (hchild_chain : ∃ rest : List ℕ,
      RankTuple.rankProfile (s.comps i).toRankTuple parent_p
        = RankTuple.rankProfile (s.comps i).toRankTuple child ++ rest)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length),
        ωs.ω l = (j' : ℕ) ∧
        ((prune (((mReloc nba s x).comps i).toPreSlice)).slice.get ⟨l, hl⟩).r < k)
    (hslot_ω : u.val = ωs.ω
      ((((mReloc nba s x).comps i).toPreSlice.take J).filter (·.s.Nonempty)).length)
    (hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
      (ψ j').val = ωs.ω
        ((((mReloc nba s x).comps i).toPreSlice.take (1 + 2 * (j':ℕ))).filter
          (·.s.Nonempty)).length)
    (hJ : J < ((mReloc nba s x).comps i).toPreSlice.length)
    (hJne : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]) := by
  have harity : (((mReloc nba s x).comps i).toPreSlice.length) = (s.comps i).arity * 2 + 1 := by
    rw [MComponent.toPreSlice_length]
    rw [show ((mReloc nba s x).comps i).arity = ((mStep nba s x).comps i).arity + 1 from rfl]
    rw [show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl]
  have hdisj_ps : ((mReloc nba s x).comps i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  let := dec
  refine parentProfileGapOfSlice nba (c := (s.comps i)) (x := x)
    (wi := Relocate.Wi σ (mStep nba s x).comps i)
    (ps := ((mReloc nba s x).comps i).toPreSlice) (k := k) (c₁ := c₁)
    harity hdisj_ps ?_ ?_ p parent_p t₀ child u J h_inj ωs hω_lt D hD_len hrk hD_le
    ψ hψ_rank hψ_parent h_parent_stays hclassify hpar_p hq_ge ht₀_ge ht₀_k hexcl_t₀
    hchild_ge hchild_lt hchild_par hchild_k hchild_chain hge hge₁ hpre_lt_k hslot_ω
    hψ_img hJ hJne hJp₁ hJp₂
  · intro j₀ hj
    exact relocated_entry_rightChild nba s x i j₀
      (by simpa [MComponent.toPreSlice_length] using hj)
  · intro m hm
    exact mergedRightChildFinalCompSlot_rc_survivor_rank_at_count nba s x dec i kdom m hm

end LeanNbadet.Determinize
