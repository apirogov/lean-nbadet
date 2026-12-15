/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transfer
public import LeanNbadet.Determinize.Modular.BufferDag
public import LeanNbadet.Determinize.Correctness.Completeness.E2

/-! # `TailComplete → accepting NBA run` (modular, via checkpoint König) -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

open LeanNbadet.Determinize.Completeness

variable {Q Symbol : Type*}

theorem tailComplete_transfer [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (i : Fin σ.m) (j r : ℕ) (hT : TailComplete nba σ (ambientDec Q) σs w i j r) :
    ∃ ss : Cslib.ωSequence Q, nba.Run w ss ∧ ∃ᶠ n in atTop, ss n ∈ nba.accept := by
  classical
  obtain ⟨t0, hreg⟩ := mRegime_of_TailComplete nba σ σs w i j r hT
  let i0 : ℕ := t0 + 1
  have hi0pos : 0 < i0 := by omega
  have hi0ge : t0 ≤ i0 := by omega
  have hkAt : ∀ (t : ℕ), t0 ≤ t →
      ∃ p : Fin ((mState nba σ σs w t).comps i).arity,
        (((mState nba σ σs w t).comps i).rank p).val = r :=
    fun t ht => (hreg.1 t ht).2.2.2.2.2.1
  let ckLen : (t : ℕ) → 0 < t → t0 ≤ t → ℕ :=
    fun t ht0 ht => (mGoodpieces nba σ σs w i hreg ht0 ht (hkAt t ht)).choose
  have ckLen_pos : ∀ (t : ℕ) (ht0 : 0 < t) (ht : t0 ≤ t), 0 < ckLen t ht0 ht :=
    fun t ht0 ht => (Classical.choose_spec (mGoodpieces nba σ σs w i hreg ht0 ht (hkAt t ht))).1
  have ckLen_spec : ∀ (t : ℕ) (ht0 : 0 < t) (ht : t0 ≤ t) {q : Q},
      q ∈ mGoodSet nba σ σs (ambientDec Q) w (t + ckLen t ht0 ht) i r
          ((hreg.1 (t + ckLen t ht0 ht) (by omega)).2.2.2.2.2.1) →
      ∃ (p : Q), p ∈ mGoodSet nba σ σs (ambientDec Q) w t i r (hkAt t ht) ∧
        RunSegAcc nba w t (ckLen t ht0 ht) p q :=
    fun t ht0 ht q hq =>
      (Classical.choose_spec (mGoodpieces nba σ σs w i hreg ht0 ht (hkAt t ht))).2 q hq
  let tsAux : ℕ → {t : ℕ // t0 ≤ t ∧ 0 < t} :=
    Nat.rec ⟨i0, ⟨hi0ge, hi0pos⟩⟩ (fun _ t =>
      ⟨t.1 + ckLen t.1 t.2.2 t.2.1, by
        refine ⟨le_trans t.2.1 (Nat.le_add_right _ _), ?_⟩
        exact lt_of_lt_of_le t.2.2 (Nat.le_add_right _ _)⟩)
  let ts : ℕ → ℕ := fun jj => (tsAux jj).1
  have ts_zero : ts 0 = i0 := rfl
  have ts_ge : ∀ jj, t0 ≤ ts jj := fun jj => (tsAux jj).2.1
  have ts_pos : ∀ jj, 0 < ts jj := fun jj => (tsAux jj).2.2
  have ts_succ : ∀ jj, ts (jj + 1) = ts jj + ckLen (ts jj) (ts_pos jj) (ts_ge jj) :=
    fun jj => rfl
  have ts_mono : ∀ jj, ts jj < ts (jj + 1) := by
    intro jj; rw [ts_succ]; have := ckLen_pos (ts jj) (ts_pos jj) (ts_ge jj); omega
  have ts_le : ∀ jj, jj ≤ ts jj := by
    intro jj; induction jj with
    | zero => exact Nat.zero_le _
    | succ jj ih => rw [ts_succ]; have := ckLen_pos (ts jj) (ts_pos jj) (ts_ge jj); omega
  have ts_mono_le : ∀ a b, a ≤ b → ts a ≤ ts b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (ts_mono _))
  let G : ℕ → Set Q := fun jj => if jj = 0 then nba.start
    else mGoodSet nba σ σs (ambientDec Q) w (ts (jj - 1)) i r (hkAt (ts (jj - 1)) (ts_ge (jj - 1)))
  let RR : ℕ → Q → Q → Prop := fun jj p q => if jj = 0
    then RunSeg nba w 0 i0 p q ∧ p ∈ nba.start
    else RunSegAcc nba w (ts (jj - 1)) (ckLen (ts (jj - 1)) (ts_pos (jj - 1)) (ts_ge (jj - 1))) p q
  have hG0 : G 0 = nba.start := by dsimp only [G]; rw [ite_eq_left rfl]
  have hGsucc : ∀ jj, G (jj + 1) = mGoodSet nba σ σs (ambientDec Q) w (ts jj) i r
      (hkAt (ts jj) (ts_ge jj)) := by
    intro jj; have hjm : (jj + 1) - 1 = jj := by omega
    dsimp only [G]; rw [ite_eq_right (by omega : ¬ (jj + 1 = 0)), hjm]
  have hRR0 : ∀ p q, RR 0 p q ↔ RunSeg nba w 0 i0 p q ∧ p ∈ nba.start := by
    intro p q; dsimp only [RR]; rw [ite_eq_left rfl]
  have hRRsucc : ∀ jj p q, RR (jj + 1) p q ↔ RunSegAcc nba w (ts jj)
      (ckLen (ts jj) (ts_pos jj) (ts_ge jj)) p q := by
    intro jj p q; have hjm : (jj + 1) - 1 = jj := by omega
    dsimp only [RR]; rw [ite_eq_right (by omega : ¬ (jj + 1 = 0)), hjm]
  have hS : ∀ jj, (G jj).Nonempty := by
    intro jj
    rcases jj with _ | jj'
    · rw [hG0]; exact hne
    · rw [hGsucc jj']
      exact mGoodSet_nonempty nba σ σs (ambientDec Q) w (ts jj') i r _
        (fun jj2 => mState_comps_sets_nonempty nba σ σs w i (ts jj') (ts_pos jj') jj2)
  have : Finite Q := Finite.of_fintype Q
  have hSfin : ∀ jj, (G jj).Finite := fun jj => (G jj).toFinite
  have hR : ∀ jj q', q' ∈ G (jj + 1) → ∃ p ∈ G jj, RR jj p q' := by
    intro jj q' hq'
    rw [hGsucc jj] at hq'
    rcases jj with _ | jj'
    · obtain ⟨j0, -, -, hset⟩ := hq'
      obtain ⟨p, hpstart, qs, hqs0, hqst, hqsrun⟩ :=
        mReachFromStart_of_Qs nba σ σs (ambientDec Q) w (ts 0) (i := i) hset
      refine ⟨p, by rw [hG0]; exact hpstart, (hRR0 p q').mpr ⟨?_, hpstart⟩⟩
      exact ⟨qs, hqs0, by simpa only [ts_zero] using hqst, fun m hm => by
        simpa only [Nat.zero_add, ts_zero] using hqsrun m (by simpa only [ts_zero] using hm)⟩
    · obtain ⟨p, hpG, hseg⟩ := ckLen_spec (ts jj') (ts_pos jj') (ts_ge jj') hq'
      exact ⟨p, by rw [hGsucc jj']; exact hpG, (hRRsucc jj' p q').mpr hseg⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite G RR hS hSfin hR
  obtain ⟨⟨segFun0, hseg0_0, hseg0_len, hseg0_exec⟩, hseg0_start⟩ :=
    (hRR0 (f 0) (f 1)).mp (hfR 0)
  have hfR' : ∀ jj, RunSegAcc nba w (ts jj) (ckLen (ts jj) (ts_pos jj) (ts_ge jj))
      (f (jj + 1)) (f (jj + 2)) :=
    fun jj => (hRRsucc jj (f (jj + 1)) (f (jj + 2))).mp (hfR (jj + 1))
  choose segFun hsegFun_0 hsegFun_len hsegFun_exec hsegFun_acc using hfR'
  let sg : ℕ → ℕ → Q := fun jj m => if jj = 0 then segFun0 m else segFun (jj - 1) (m - ts (jj - 1))
  have sg_zero : ∀ m, sg 0 m = segFun0 m := by intro m; dsimp only [sg]; rw [ite_eq_left rfl]
  have sg_succ : ∀ jj m, sg (jj + 1) m = segFun jj (m - ts jj) := by
    intro jj m; have hjm : (jj + 1) - 1 = jj := by omega
    dsimp only [sg]; rw [ite_eq_right (by omega : ¬ (jj + 1 = 0)), hjm]
  have sg_exec0 : ∀ m < i0, nba.Tr (sg 0 m) (w m) (sg 0 (m + 1)) := by
    intro m hm; simpa only [sg_zero, Nat.zero_add] using hseg0_exec m hm
  have sg_exec : ∀ jj m, ts jj ≤ m → m < ts (jj + 1) →
      nba.Tr (sg (jj + 1) m) (w m) (sg (jj + 1) (m + 1)) := by
    intro jj m hbase htop
    have hlt : m - ts jj < ckLen (ts jj) (ts_pos jj) (ts_ge jj) := by have := ts_succ jj; omega
    have hex := hsegFun_exec jj (m - ts jj) hlt
    rw [sg_succ jj m, sg_succ jj (m + 1)]
    rw [show ts jj + (m - ts jj) = m from by omega] at hex
    rw [show m - ts jj + 1 = m + 1 - ts jj from by omega] at hex
    exact hex
  have sg_bdry0 : sg 0 (ts 0) = sg 1 (ts 0) := by
    rw [sg_zero, sg_succ 0 (ts 0), show ts 0 - ts 0 = 0 from by omega, hsegFun_0 0,
      ts_zero, hseg0_len]
  have ts_unbdd : ∀ n, ∃ jj, n ≤ ts jj := fun n => ⟨n, ts_le n⟩
  let segIdx : ℕ → ℕ := fun n => Nat.find (ts_unbdd n)
  have hidx_spec : ∀ n, n ≤ ts (segIdx n) := fun n => Nat.find_spec (ts_unbdd n)
  have hidx_le : ∀ n jj, n ≤ ts jj → segIdx n ≤ jj := fun n jj hj => Nat.find_min' (ts_unbdd n) hj
  have segIdx_eq : ∀ n jj, segIdx n = jj ↔ n ≤ ts jj ∧ (jj = 0 ∨ ts (jj - 1) < n) := by
    intro n jj
    constructor
    · intro h
      refine ⟨by rw [← h]; exact hidx_spec n, ?_⟩
      rcases jj with _ | jj'
      · exact Or.inl rfl
      · refine Or.inr ?_
        by_contra hcon; push Not at hcon
        have hle : segIdx n ≤ jj' := hidx_le n jj' hcon
        have hmono := ts_mono_le (segIdx n) jj' hle
        rw [h] at hmono; omega
    · rintro ⟨hj, rfl | hjlt⟩
      · apply Nat.le_zero.mp; exact hidx_le n 0 hj
      · apply le_antisymm
        · exact hidx_le n jj hj
        · by_contra hcon; push Not at hcon
          have hle : segIdx n ≤ jj - 1 := Nat.le_pred_of_lt hcon
          have hmono := ts_mono_le (segIdx n) (jj - 1) hle
          have hsp := hidx_spec n
          omega
  have sg_bdry_at : ∀ jj, 1 ≤ jj → sg jj (ts jj) = sg (jj + 1) (ts jj) := by
    intro jj hj
    rcases jj with _ | jj'
    · omega
    · rw [sg_succ jj' (ts (jj' + 1)), sg_succ (jj' + 1) (ts (jj' + 1))]
      rw [show ts (jj' + 1) - ts jj' = ckLen (ts jj') (ts_pos jj') (ts_ge jj')
        from by have := ts_succ jj'; omega]
      rw [hsegFun_len jj', show ts (jj' + 1) - ts (jj' + 1) = 0 from by omega, hsegFun_0 (jj' + 1)]
  let run : ℕ → Q := fun n => sg (segIdx n) n
  have hrun0 : run 0 = segFun0 0 := by
    have hidx0 : segIdx 0 = 0 := by
      apply Nat.le_zero.mp; exact hidx_le 0 0 (by rw [ts_zero]; exact Nat.zero_le _)
    rw [show run 0 = sg (segIdx 0) 0 from rfl, hidx0, sg_zero]
  have hrun_trans : ∀ n, nba.Tr (run n) (w n) (run (n + 1)) := by
    intro n
    set m := segIdx n with hm
    obtain ⟨hnj, hcase⟩ := (segIdx_eq n m).mp hm.symm
    by_cases hnext : n + 1 ≤ ts m
    · have hidx1 : segIdx (n + 1) = m := by
        refine (segIdx_eq (n + 1) m).mpr ⟨hnext, ?_⟩
        rcases hcase with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      rcases hcase with h0 | hlt
      · rw [h0] at hnj hnext hidx1
        have hnlt : n < i0 := by rw [ts_zero] at hnj hnext; omega
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact sg_exec0 n hnlt
      · have hpos : 1 ≤ m := by
          by_contra hcon; push Not at hcon
          have hsp := hidx_spec n; rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt; omega
        have hbase : ts (m - 1) ≤ n := le_of_lt hlt
        have hjj : m - 1 + 1 = m := by omega
        have htop : n < ts (m - 1 + 1) := by
          rw [hjj]; exact lt_of_lt_of_le (Nat.lt_succ_self n) hnext
        have hs := sg_exec (m - 1) n hbase htop
        rw [hjj] at hs
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact hs
    · push Not at hnext
      have hjeq : n = ts m := by omega
      have hidx1 : segIdx (n + 1) = m + 1 := by
        refine (segIdx_eq (n + 1) (m + 1)).mpr ⟨by have := ts_mono m; omega, ?_⟩
        exact Or.inr (by rw [show m + 1 - 1 = m from by omega]; omega)
      rcases hcase with h0 | hlt
      · rw [h0] at hjeq hidx1
        have hs := sg_exec 0 (ts 0) le_rfl (ts_mono 0)
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq, sg_bdry0]
        exact hs
      · have hpos : 1 ≤ m := by
          by_contra hcon; push Not at hcon
          have hsp := hidx_spec n; rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt; omega
        have hs := sg_exec m (ts m) le_rfl (ts_mono m)
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq, sg_bdry_at m hpos]
        exact hs
  have hfreq : ∀ jj, ∃ a, ts jj < a ∧ a ≤ ts (jj + 1) ∧ sg (jj + 1) a ∈ nba.accept := by
    intro jj
    obtain ⟨rr, hr, hacc⟩ := hsegFun_acc jj
    refine ⟨ts jj + (rr + 1), by omega, ?_, ?_⟩
    · have := ts_succ jj; omega
    · rw [sg_succ jj (ts jj + (rr + 1)), show ts jj + (rr + 1) - ts jj = rr + 1 from by omega]
      exact hacc
  refine ⟨run, ⟨?_, ?_⟩, ?_⟩
  · change (run 0 : Q) ∈ nba.start
    rw [hrun0, hseg0_0]; exact hseg0_start
  · intro n; exact hrun_trans n
  · rw [frequently_atTop]
    intro N
    obtain ⟨a, hgt, hle, hacc⟩ := hfreq N
    refine ⟨a, by have := ts_le N; omega, ?_⟩
    have hidx1 : segIdx a = N + 1 := by
      refine (segIdx_eq a (N + 1)).mpr ⟨hle, Or.inr ?_⟩
      rw [show N + 1 - 1 = N from by omega]; exact hgt
    change (run a : Q) ∈ nba.accept
    rw [show run a = sg (segIdx a) a from rfl, hidx1]
    exact hacc

/-- **The m-general language theorem, modulo the analysis obligations only.**
The completeness transfer (`hCompleteTransfer`) is now discharged by
`tailComplete_transfer`; `hCompleteAnalysis` by `tailComplete_of_accepts_of_settled`
(using `hzero_red`).  What remains are the three analysis facts: `hnred`
(`mK` eventually not red), `hev` (events nonempty at `k`-hits), and `hzero_red`
(rank `0` red only finitely often in green-`0` tuples). -/
theorem modular_language [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) (k : ℕ)
    (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
      (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
      (ambientDec Q) = k)
    (hnred : ∀ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
      (ambientDec Q) = k →
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q)
        ∉ mRed nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q))
    (hev : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q) = k →
      (mEvents nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
        (ambientDec Q)).Nonempty)
    (hzero_red : ∀ i : Fin σ.m,
      (∃ᶠ n in atTop,
        0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) i).green) →
      ∀ᶠ n in atTop,
        0 ∉ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) i).red) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔ ωAcceptor.Accepts nba w :=
  modular_language_of_not_mRed nba σ σs (ambientDec Q) w hSCC k hklt hdom hhits hnred hev
    (fun hacc => tailComplete_of_accepts_of_settled nba σ σs (ambientDec Q) w hne htotal hacc
      hzero_red)
    (fun i j r hT => tailComplete_transfer nba σ σs w hne i j r hT)

end LeanNbadet.Determinize
