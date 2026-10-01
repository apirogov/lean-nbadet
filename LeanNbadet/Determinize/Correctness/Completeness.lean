import LeanNbadet.Determinize.Correctness.Packaging
import LeanNbadet.Prelim.Konig

/-!
# WP-E — completeness (`lem:dpa_to_nba`, thesis det:1536–1953)

The thesis-literal route: witness extraction (E0), the run-DAG (E1),
`good(i)` and `lem:goodpieces` (E2), and the checkpoint-DAG/König finale
(E3).  This module starts with E0's groundwork.
-/

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- Nothing lies to the left of position `0`, so the left union at `0` is
    empty. -/
lemma leftUnion_zero {poolSize : ℕ} (c : Component Q poolSize)
    (h : 0 < c.arity) :
    leftUnion c ⟨0, h⟩ = ∅ := by
  rw [leftUnion]
  ext q
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j
  omega

/-- **The reduced successors of the leftmost position are always nonempty:**
    `Δ(S_0) = image(S_0) \ image(∅) = image(S_0)`, nonempty by the
    component's nonemptiness and NBA totality. -/
lemma reducedSucc_zero_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (reducedSucc nba c ⟨0, c.arity_pos⟩ x).Nonempty := by
  obtain ⟨q, hq⟩ := c.nonempty ⟨0, c.arity_pos⟩
  obtain ⟨q', hq'⟩ := htotal q x
  refine ⟨q', ?_, ?_⟩
  · rw [LTS.mem_setImage]
    exact ⟨q, hq, hq'⟩
  · rw [leftUnion_zero c c.arity_pos]
    intro hmem
    rw [LTS.mem_setImage] at hmem
    obtain ⟨r, hr, -⟩ := hmem
    exact hr

/-- **Rank `0` is never red** (for total NBAs with nonempty slices).  The
    leftmost parent's reduced successors are nonempty, so a nonempty entry
    precedes — or is — the rank-`0` right child; it is therefore either
    held/emitted directly or absorbed into a later consolidation, and in
    both cases rank `0` (the minimum) survives `prune`. -/
lemma zero_not_red [Fintype Q] (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    0 ∉ (prune (step nba c x)).red := by
  by_cases h0 : ∃ p : Fin c.arity, (c.rank p : ℕ) = 0
  swap
  · -- no rank-0 parent: rank 0 does not appear in the pre-slice at all
    intro hred
    simp only [prune, Set.mem_setOf_eq] at hred
    have hmem : (0 : ℕ) ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).imgAlphaHat :=
      (List.mem_filter.mp hred).1
    obtain ⟨e, he, her⟩ := imgAlphaHat_rank_of_entry (step nba c x) 0 hmem
    rcases step_entry_shape nba c x e he with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have hpool : 0 < poolSize + (p : ℕ) := by
        have := (c.rank ⟨0, c.arity_pos⟩).isLt
        omega
      exact hpool.ne' her
    · exact h0 ⟨p, her⟩
  obtain ⟨k₀, hk₀⟩ := h0
  have hb : 2 * (k₀ : ℕ) + 1 < (step nba c x).length := by
    rw [step_length]
    have := k₀.isLt
    omega
  set e_b : PreEntry Q := ⟨rightChild nba c k₀ x, 0⟩ with heb
  have hget : (step nba c x)[2 * (k₀ : ℕ) + 1]'hb = e_b := by
    rw [step_entry_rightChild nba c x k₀ hb, heb]
    exact congrArg (fun r => (⟨rightChild nba c k₀ x, r⟩ : PreEntry Q)) hk₀
  by_cases hne_b : e_b.s.Nonempty
  · -- the rank-0 entry is nonempty: it survives directly (rank ≤ 0)
    have hmem_b : e_b ∈ step nba c x := by
      rw [← hget]
      exact List.getElem_mem hb
    obtain ⟨e', he'mem, _, he'r⟩ :=
      nonempty_entry_survives_prune_rank_le (step nba c x) e_b hmem_b hne_b
    have he'r0 : e'.r = 0 := by
      have : e_b.r = 0 := rfl
      omega
    have hmem0 : (0 : ℕ) ∈ (prune (step nba c x)).slice.map (·.r) :=
      List.mem_map.mpr ⟨e', he'mem, he'r0⟩
    rintro hred
    simp only [prune, Set.mem_setOf_eq] at hred
    exact (of_decide_eq_true (List.mem_filter.mp hred).2) hmem0
  · -- the rank-0 entry is empty: find a nonempty entry before it and absorb
    have hfront : ∃ z ∈ (step nba c x).take (2 * (k₀ : ℕ) + 1), z.s.Nonempty := by
      by_cases hk0 : (k₀ : ℕ) = 0
      · -- position 1: the left sibling of the rank-0 entry must be nonempty
        have hfin : k₀ = ⟨0, c.arity_pos⟩ := Fin.ext hk0
        have hL : (leftChild nba c ⟨0, c.arity_pos⟩ x).Nonempty := by
          by_contra hLne
          have hLe : leftChild nba c ⟨0, c.arity_pos⟩ x = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp hLne
          have hRne : (rightChild nba c ⟨0, c.arity_pos⟩ x).Nonempty := by
            rw [Set.nonempty_iff_ne_empty]
            intro hR0
            have hΔne : reducedSucc nba c ⟨0, c.arity_pos⟩ x ≠ ∅ :=
              (reducedSucc_zero_nonempty nba c x htotal).ne_empty
            have hun := reducedSucc_eq_leftChild_union_rightChild nba c ⟨0, c.arity_pos⟩ x
            rw [hun, hLe, hR0, Set.empty_union] at hΔne
            exact hΔne rfl
          have heq : e_b.s = rightChild nba c ⟨0, c.arity_pos⟩ x := by
            rw [heb, hfin]
          exact hne_b (heq ▸ hRne)
        refine ⟨⟨leftChild nba c ⟨0, c.arity_pos⟩ x, poolSize + 0⟩, ?_, hL⟩
        rw [List.mem_take_iff_getElem]
        refine ⟨0, ?_, ?_⟩
        · rw [step_length]
          have := c.arity_pos
          omega
        · exact step_entry_leftChild nba c x ⟨0, c.arity_pos⟩ (by
            rw [step_length]
            have := c.arity_pos
            omega)
      · -- k₀ > 0: one of positions 0/1 is nonempty
        have hkpos : 1 ≤ (k₀ : ℕ) := by omega
        have hΔne : reducedSucc nba c ⟨0, c.arity_pos⟩ x ≠ ∅ :=
          (reducedSucc_zero_nonempty nba c x htotal).ne_empty
        have hun := reducedSucc_eq_leftChild_union_rightChild nba c ⟨0, c.arity_pos⟩ x
        by_cases hL : (leftChild nba c ⟨0, c.arity_pos⟩ x).Nonempty
        · refine ⟨⟨leftChild nba c ⟨0, c.arity_pos⟩ x, poolSize + 0⟩, ?_, hL⟩
          rw [List.mem_take_iff_getElem]
          refine ⟨0, ?_, ?_⟩
          · rw [step_length]
            have := c.arity_pos
            omega
          · exact step_entry_leftChild nba c x ⟨0, c.arity_pos⟩ (by
              rw [step_length]
              have := c.arity_pos
              omega)
        · have hLe : leftChild nba c ⟨0, c.arity_pos⟩ x = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp hL
          have hR : (rightChild nba c ⟨0, c.arity_pos⟩ x).Nonempty := by
            rw [Set.nonempty_iff_ne_empty]
            intro hR0
            rw [hun, hLe, hR0, Set.empty_union] at hΔne
            exact hΔne rfl
          refine ⟨⟨rightChild nba c ⟨0, c.arity_pos⟩ x,
            (c.rank ⟨0, c.arity_pos⟩ : ℕ)⟩, ?_, hR⟩
          rw [List.mem_take_iff_getElem]
          refine ⟨1, ?_, ?_⟩
          · rw [step_length]
            have := c.arity_pos
            omega
          · exact step_entry_rightChild nba c x ⟨0, c.arity_pos⟩ (by
              rw [step_length]
              have := c.arity_pos
              omega)
    have hdec : step nba c x =
        (step nba c x).take (2 * (k₀ : ℕ) + 1) ++ e_b ::
          (step nba c x).drop (2 * (k₀ : ℕ) + 2) := by
      conv_lhs => rw [← List.take_append_drop (2 * (k₀ : ℕ) + 1) (step nba c x)]
      rw [List.drop_eq_getElem_cons hb, hget]
    obtain ⟨x', hx'mem, hx'r⟩ := pruneWalk_absorb_of_later_empty
      ((step nba c x).take (2 * (k₀ : ℕ) + 1))
      ((step nba c x).drop (2 * (k₀ : ℕ) + 2))
      none [] ⟨[], [], []⟩ e_b hne_b hfront
    have hx'r0 : x'.r = 0 := by
      have : e_b.r = 0 := rfl
      omega
    have hmem0 : (0 : ℕ) ∈ (prune (step nba c x)).slice.map (·.r) := by
      refine List.mem_map.mpr ⟨x', ?_, hx'r0⟩
      show x' ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).sliceRev.reverse
      rw [hdec]
      exact hx'mem
    rintro hred
    simp only [prune, Set.mem_setOf_eq] at hred
    exact (of_decide_eq_true (List.mem_filter.mp hred).2) hmem0

/-- **The identity-strategy macro-state sequence from the canonical
    initial state** (the abstract run the DPA's states correspond to). -/
noncomputable def pipeSeq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) : ℕ → MacroStateAt Q :=
  macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne) w
    (htrans_of_total nba htotal w)

/-- The prune of the `n`-th pipeline transition (the object whose
    `domRank`/`green`/`red`/`priority` drive acceptance). -/
noncomputable def pipePrune [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) : PruneResult Q :=
  prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))

/-- **Pigeonhole:** if no fixed value `p < e` occurs infinitely often, then
    eventually the sequence is `≥ e`. -/
lemma eventually_ge_of_no_iio (f : ℕ → ℕ) (e : ℕ)
    (h : ∀ p < e, ¬ ∃ᶠ n in atTop, f n = p) :
    ∀ᶠ n in atTop, e ≤ f n := by
  have key : ∀ m, (∀ p < m, ¬ ∃ᶠ n in atTop, f n = p) →
      ∀ᶠ n in atTop, m ≤ f n := by
    intro m
    induction m with
    | zero => intro _; exact Filter.Eventually.of_forall (fun n => Nat.zero_le _)
    | succ m ih =>
      intro hm
      have hprev := ih (fun p hp => hm p (Nat.lt_succ_of_lt hp))
      have hm' : ∀ᶠ n in atTop, f n ≠ m :=
        Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
      exact (hprev.and hm').mono (fun n hn => by omega)
  exact key e h

/-- **E0 — witness extraction (det:1691–1705).**  From DPA acceptance, extract
    the rank `k` witnessing acceptance: `k` is infinitely often the dominating
    rank and green; no rank `< k` is infinitely often active; and `k` is
    finitely often red — for `k = 0` even never red (`zero_not_red`). -/
theorem exists_rank_witness [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (hacc : ωAcceptor.Accepts
      (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)) w) :
    ∃ k : ℕ,
      (∃ᶠ n in atTop, (pipePrune nba hne htotal w n).domRank = k
        ∧ k ∈ (pipePrune nba hne htotal w n).green)
      ∧ (∀ᶠ n in atTop, ∀ r, r ∈ (pipePrune nba hne htotal w n).green
            ∪ (pipePrune nba hne htotal w n).red → k ≤ r)
      ∧ (k = 0 → ∀ n, k ∉ (pipePrune nba hne htotal w n).red)
      ∧ (0 < k → ∀ᶠ n in atTop, k ∉ (pipePrune nba hne htotal w n).red) := by
  obtain ⟨e, heven, hio, hno⟩ := hacc
  obtain ⟨k, hk2⟩ : ∃ k, e = 2 * k := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k, by omega⟩
  have hprio := prioSeq_eq_pipeline nba htotal hne w
  have hio' : ∃ᶠ n in atTop, (pipePrune nba hne htotal w n).priority = e :=
    hio.mono (fun n hn => by rw [hprio n] at hn; exact hn)
  have hno' : ∀ p < e, ¬ ∃ᶠ n in atTop, (pipePrune nba hne htotal w n).priority = p := by
    intro p hp hf
    exact hno p hp (hf.mono (fun n hn => by rw [hprio n]; exact hn))
  -- (1) infinitely often: domRank = k and k green
  have hio_green : ∃ᶠ n in atTop, (pipePrune nba hne htotal w n).domRank = k
      ∧ k ∈ (pipePrune nba hne htotal w n).green := by
    refine hio'.mono ?_
    intro n hn
    have hn' : (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).priority
        = e := by
      simpa only [pipePrune] using hn
    have hEven : Even
        (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).priority := by
      rw [hn']
      exact heven
    have hgr := (priority_even_iff_green
      (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).mp hEven
    have h2 := priority_eq_2_domRank_of_green
      (step nba ((pipeSeq nba hne htotal w) n).comp (w n)) hgr
    have hdom : (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).domRank
        = k := by
      omega
    exact ⟨by simpa only [pipePrune] using hdom,
      by simpa only [pipePrune] using (hdom ▸ hgr)⟩
  -- (2) no rank below k is infinitely often active
  have hno_small : ∀ r < k, ¬ ∃ᶠ n in atTop,
      r ∈ (pipePrune nba hne htotal w n).green
        ∪ (pipePrune nba hne htotal w n).red := by
    intro r hrk hf
    have hf' : ∃ᶠ n in atTop,
        r ∈ (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).green
          ∪ (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).red := by
      refine hf.mono ?_
      intro n hn
      simpa only [pipePrune] using hn
    have hsmall : ∃ᶠ n in atTop,
        (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).priority < e := by
      refine hf'.mono ?_
      intro n hn
      have hle := priority_le_two_domRank_add_one_of_active
        (step nba ((pipeSeq nba hne htotal w) n).comp (w n)) hn
      have hdisj : r ∈ (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).green
          ∨ r ∈ (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).red := by
        simpa only [Set.mem_union] using hn
      have hdom := hdisj.elim
        (domRank_le_of_green (step nba ((pipeSeq nba hne htotal w) n).comp (w n)) r)
        (domRank_le_of_red (step nba ((pipeSeq nba hne htotal w) n).comp (w n)) r)
      omega
    have hshort : ∃ᶠ n in atTop, (pipePrune nba hne htotal w n).priority < e := by
      refine hsmall.mono ?_
      intro n hn
      simpa only [pipePrune] using hn
    have hge := eventually_ge_of_no_iio
      (fun n => (pipePrune nba hne htotal w n).priority) e hno'
    obtain ⟨n, h1, h2⟩ := (hshort.and_eventually hge).exists
    omega
  -- (3) eventually no rank below k is active
  have hno_active : ∀ᶠ n in atTop, ∀ r, r ∈ (pipePrune nba hne htotal w n).green
      ∪ (pipePrune nba hne htotal w n).red → k ≤ r := by
    have key : ∀ m, (∀ r < m, ¬ ∃ᶠ n in atTop,
          r ∈ (pipePrune nba hne htotal w n).green
            ∪ (pipePrune nba hne htotal w n).red) →
        ∀ᶠ n in atTop, ∀ r < m, r ∉ (pipePrune nba hne htotal w n).green
          ∪ (pipePrune nba hne htotal w n).red := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Filter.Eventually.of_forall (fun n r hr => absurd hr (Nat.not_lt_zero r))
      | succ m ih =>
        intro hm
        have h1 := ih (fun r hr => hm r (Nat.lt_succ_of_lt hr))
        have h2 : ∀ᶠ n in atTop, m ∉ (pipePrune nba hne htotal w n).green
            ∪ (pipePrune nba hne htotal w n).red :=
          Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
        exact (h1.and h2).mono (fun n hn r hr =>
          match Nat.lt_succ_iff_lt_or_eq.mp hr with
          | Or.inl hlt => hn.1 r hlt
          | Or.inr heq => heq ▸ hn.2)
    exact (key k hno_small).mono (fun n hn r hr =>
      le_of_not_gt (fun hlt => hn r hlt hr))
  refine ⟨k, hio_green, hno_active, ?_, ?_⟩
  · -- k = 0: never red
    intro hk0 n
    rw [hk0]
    exact zero_not_red nba ((pipeSeq nba hne htotal w) n).comp (w n) htotal
  · -- 0 < k: k only finitely often red (else the odd priority 2k-1 i.o.)
    intro hkpos
    by_contra h
    have hfreq : ∃ᶠ n in atTop, k ∈ (pipePrune nba hne htotal w n).red :=
      (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
    have hodd : ∃ᶠ n in atTop,
        (pipePrune nba hne htotal w n).priority = 2 * max 1 k - 1 := by
      refine (hfreq.and_eventually hno_active).mono ?_
      intro n hn
      obtain ⟨hred, hna⟩ := hn
      have hred' : k ∈ (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).red := by
        simpa only [pipePrune] using hred
      have hkG : k ∉ (prune (step nba ((pipeSeq nba hne htotal w) n).comp (w n))).green :=
        not_mem_green_of_mem_red _ hred'
      have hdomle : (pipePrune nba hne htotal w n).domRank = k := by
        refine le_antisymm ?_ ?_
        · have := domRank_le_of_red
            (step nba ((pipeSeq nba hne htotal w) n).comp (w n)) k hred'
          simpa only [pipePrune] using this
        · by_contra hlt
          have hlt' : (pipePrune nba hne htotal w n).domRank < k := lt_of_not_ge hlt
          have hmemA := domRank_mem_green_or_red_of_red
            (step nba ((pipeSeq nba hne htotal w) n).comp (w n)) hred'
          have hmemA' : (pipePrune nba hne htotal w n).domRank
              ∈ (pipePrune nba hne htotal w n).green
                ∪ (pipePrune nba hne htotal w n).red := by
            simpa only [pipePrune] using hmemA
          exact (not_le_of_gt hlt') (hna _ hmemA')
      have hformula : (pipePrune nba hne htotal w n).priority
          = 2 * max 1 (pipePrune nba hne htotal w n).domRank - 1 := by
        have := priority_eq_of_domRank_red
          (step nba ((pipeSeq nba hne htotal w) n).comp (w n)) (hdomle.symm ▸ hred')
        simpa only [pipePrune] using this
      rw [hformula, hdomle]
    exact hno' (2 * max 1 k - 1) (by omega) hodd

/-! ## E1 — the run-DAG (det:1557–1568)

Level `i` has the sets of the `i`-th macro state as nodes; an edge
`S_{i,j} → S_{i+1,j'}` exists when the reduced successors of `S_{i,j}`
land in `S_{i+1,j'}`; the edge is MARKED when all of them are accepting;
a BAD PATH is an infinite path of unmarked edges. -/

/-- The `j`-th set of the `i`-th macro state — a node of the run-DAG. -/
def S [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity) : Set Q :=
  (pipeSeq nba hne htotal w i).comp.sets j

/-- The piece of reduced successors of `S_{i,j}` that lands in
    `S_{i+1,j'}`. -/
def dagPiece [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    (j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity) : Set Q :=
  reducedSucc nba (pipeSeq nba hne htotal w i).comp j (w i)
    ∩ S nba hne htotal w (i + 1) j'

/-- A run-DAG edge: the piece is nonempty (det:1557–1563). -/
def dagEdge [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    (j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity) : Prop :=
  (dagPiece nba hne htotal w i j j').Nonempty

/-- A marked edge: only accepting reduced successors of the source set
    land in the target set (det:1564–1567). -/
def dagMarked [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    (j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity) : Prop :=
  dagPiece nba hne htotal w i j j' ⊆ nba.accept

/-- A bad path of the run-DAG: every edge along it is unmarked
    (det:1568). -/
def BadPath [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) : Prop :=
  ∃ (p : ℕ → ℕ) (hp : ∀ i, p i < (pipeSeq nba hne htotal w i).comp.arity),
    (∀ i, dagEdge nba hne htotal w i ⟨p i, hp i⟩ ⟨p (i + 1), hp (i + 1)⟩)
    ∧ (∀ i, ¬ dagMarked nba hne htotal w i ⟨p i, hp i⟩ ⟨p (i + 1), hp (i + 1)⟩)

/-- Transport a run-DAG edge across a propositionally equal time index. -/
lemma dagEdge_reindex [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {a b : ℕ} (h : a = b) {p₁ p₂ : ℕ}
    (ha1 : p₁ < (pipeSeq nba hne htotal w a).comp.arity)
    (ha2 : p₂ < (pipeSeq nba hne htotal w (a + 1)).comp.arity)
    (hb1 : p₁ < (pipeSeq nba hne htotal w b).comp.arity)
    (hb2 : p₂ < (pipeSeq nba hne htotal w (b + 1)).comp.arity)
    (hedge : dagEdge nba hne htotal w a ⟨p₁, ha1⟩ ⟨p₂, ha2⟩) :
    dagEdge nba hne htotal w b ⟨p₁, hb1⟩ ⟨p₂, hb2⟩ := by
  subst h
  exact hedge

/-- Transport an unmarkedness witness across a propositionally equal time
    index. -/
lemma not_dagMarked_reindex [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {a b : ℕ} (h : a = b) {p₁ p₂ : ℕ}
    (ha1 : p₁ < (pipeSeq nba hne htotal w a).comp.arity)
    (ha2 : p₂ < (pipeSeq nba hne htotal w (a + 1)).comp.arity)
    (hb1 : p₁ < (pipeSeq nba hne htotal w b).comp.arity)
    (hb2 : p₂ < (pipeSeq nba hne htotal w (b + 1)).comp.arity)
    (hnm : ¬ dagMarked nba hne htotal w a ⟨p₁, ha1⟩ ⟨p₂, ha2⟩) :
    ¬ dagMarked nba hne htotal w b ⟨p₁, hb1⟩ ⟨p₂, hb2⟩ := by
  subst h
  exact hnm

/-- **The key content of an unmarked edge:** it carries a non-accepting
    reduced successor into the target. -/
lemma exists_nacc_of_not_marked [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    (j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity)
    (hedge : dagEdge nba hne htotal w i j j')
    (hnm : ¬ dagMarked nba hne htotal w i j j') :
    ∃ q ∈ dagPiece nba hne htotal w i j j', q ∉ nba.accept := by
  obtain ⟨q, hq⟩ := hedge
  rw [dagMarked] at hnm
  by_contra h
  push_neg at h
  exact hnm fun q' hq' => h q' hq'

/-- **Successor coverage:** every reduced successor of a level-`i` node
    lands in some level-`(i+1)` node — `prune`/`merge`/`normalize` only
    remove empty entries and union sets, so the successor must reappear. -/
lemma successor_coverage [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    {q : Q} (hq : q ∈ reducedSucc nba (pipeSeq nba hne htotal w i).comp j (w i)) :
    ∃ j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity,
      q ∈ (pipeSeq nba hne htotal w (i + 1)).comp.sets j' := by
  have hposN : 0 < (normalize (prune (step nba
      ((pipeSeq nba hne htotal w i).comp) (w i))).slice).length :=
    htrans_of_total nba htotal w i ((pipeSeq nba hne htotal w i))
  -- 1. q lies in a step entry (left or right child of node j)
  have hunion := reducedSucc_eq_leftChild_union_rightChild nba
    ((pipeSeq nba hne htotal w i).comp) j (w i)
  have hstep : q ∈ ⋃ e ∈ step nba ((pipeSeq nba hne htotal w i).comp) (w i), e.s := by
    simp only [Set.mem_iUnion]
    have hdisj : q ∈ leftChild nba ((pipeSeq nba hne htotal w i).comp) j (w i)
        ∨ q ∈ rightChild nba ((pipeSeq nba hne htotal w i).comp) j (w i) := by
      have hq2 := hq
      rw [hunion] at hq2
      exact hq2
    rcases hdisj with h | h
    · refine ⟨⟨leftChild nba ((pipeSeq nba hne htotal w i).comp) j (w i),
        ((pipeSeq nba hne htotal w i).poolSize + (j : ℕ))⟩, ?_, h⟩
      simp only [step, List.mem_flatMap, List.mem_range]
      refine ⟨(j : ℕ), j.isLt, ?_⟩
      rw [dif_pos j.isLt]
      simp
    · refine ⟨⟨rightChild nba ((pipeSeq nba hne htotal w i).comp) j (w i),
        (((pipeSeq nba hne htotal w i).comp.rank j : ℕ))⟩, ?_, h⟩
      simp only [step, List.mem_flatMap, List.mem_range]
      refine ⟨(j : ℕ), j.isLt, ?_⟩
      rw [dif_pos j.isLt]
      simp
  -- 2-4. prune/merge/normalize preserve the union
  have hprune := prune_preserves_union (step nba ((pipeSeq nba hne htotal w i).comp) (w i)) hstep
  have hmg := mergeSlice_union
    (identityMergeSpec (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
      (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank
      (by have hlen := normalize_length
            (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
          omega))
    q hprune
  have hnorm := normalize_preserves_union _ q hmg
  -- 5. transport to the transition slice (bare list equality via the identities)
  have heq : normalize (mergeSlice (prune (step nba
        ((pipeSeq nba hne htotal w i).comp) (w i))).slice
        (identityMergeSpec (prune (step nba
          ((pipeSeq nba hne htotal w i).comp) (w i))).slice
          (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank
          (by have hlen := normalize_length
                (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
              omega)))
      = transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
          (identityMergeStrategy Q) hposN := by
    rw [transSliceM_identity]
    rw [show normalize (mergeSlice (prune (step nba
          ((pipeSeq nba hne htotal w i).comp) (w i))).slice
          (identityMergeSpec (prune (step nba
            ((pipeSeq nba hne htotal w i).comp) (w i))).slice
            (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank
            (by have hlen := normalize_length
                  (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
                omega)))
          = normalize (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
      from by rw [mergeSlice_identity]]
  have hnorm' : q ∈ ⋃ e ∈ transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (identityMergeStrategy Q) hposN, e.s := by
    rw [← heq]
    exact hnorm
  -- 6. extract the target node
  rw [Set.mem_iUnion] at hnorm'
  obtain ⟨e, hqe⟩ := hnorm'
  rw [Set.mem_iUnion] at hqe
  obtain ⟨he, hqe⟩ := hqe
  have heL : e ∈ (transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (identityMergeStrategy Q) hposN) := he
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp heL
  refine ⟨⟨k, ?_⟩, ?_⟩
  · change k < (transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (identityMergeStrategy Q) hposN).length
    exact hk
  · change q ∈ ((transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (identityMergeStrategy Q) hposN).get ⟨k, hk⟩).s
    rw [List.get_eq_getElem, hget]
    exact hqe

/-! ## E2 — `good(i)` and the interval argument (det:1691–1913)

The rank-k set exists at every time `i ≥ i₀`; `good(i)` is the union of the
nodes from the maximal bad-path starting index up to the rank-k set. -/

/-- **Rank surjectivity for `preSliceToComponent_normalize` outputs:** the
    dense normalized ranks hit every value below the arity. -/
lemma preSliceToComponent_normalize_rank_surjective (ps : PreSlice Q)
    (hpos : 0 < (normalize ps).length)
    (hne : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).s.Nonempty)
    (hdj : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s)
    {k : ℕ} (hk : k < (preSliceToComponent_normalize ps hpos hne hdj).arity) :
    ∃ j : Fin (preSliceToComponent_normalize ps hpos hne hdj).arity,
      ((preSliceToComponent_normalize ps hpos hne hdj).rank j : ℕ) = k := by
  have hk' : k < (normalize ps).length := hk
  obtain ⟨j, hj, hjr⟩ := normalize_rank_surjective ps k (by rw [← normalize_length]; exact hk')
  refine ⟨⟨j, ?_⟩, ?_⟩
  · show j < (normalize ps).length
    rw [normalize_length]
    exact hj
  · have hj' : j < (normalize ps).length := by rw [normalize_length]; exact hj
    show (((normalize ps).get ⟨j, hj'⟩).r) = k
    rw [List.get_eq_getElem]
    exact hjr

/-- One pipeline step at the macro-state level. -/
lemma pipeSeq_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ) :
    pipeSeq nba hne htotal w (i + 1)
      = macroTransition nba (pipeSeq nba hne htotal w i) (w i)
          (identityMergeStrategy Q)
          (htrans_of_total nba htotal w i (pipeSeq nba hne htotal w i)) := by
  change macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne) w
      (htrans_of_total nba htotal w) (i + 1)
    = macroTransition nba (macroStateSeqσ nba (identityMergeStrategy Q)
        (initialMacroState nba hne) w (htrans_of_total nba htotal w) i)
        (w i) (identityMergeStrategy Q)
        (htrans_of_total nba htotal w i (macroStateSeqσ nba (identityMergeStrategy Q)
          (initialMacroState nba hne) w (htrans_of_total nba htotal w) i))
  rw [macroStateSeqσ_succ]

/-- The component of the `(i+1)`-th macro state is the `msComponentTransition`
    output (the identity-strategy transition). -/
lemma pipeSeq_comp_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ) :
    (pipeSeq nba hne htotal w (i + 1)).comp
      = msComponentTransition nba ((pipeSeq nba hne htotal w i).comp) (w i)
          (identityMergeStrategy Q)
          (htrans_of_total nba htotal w i ((pipeSeq nba hne htotal w i))) := by
  cases pipeSeq_succ nba hne htotal w i
  rfl

/-- Rank surjectivity for `msComponentTransition` outputs (the macro-state
    transitions): dense ranks hit every value below the arity. -/
lemma msComponentTransition_rank_surjective [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    {k : ℕ} (hk : k < (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity) :
    ∃ j : Fin (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity,
      ((msComponentTransition nba c x (identityMergeStrategy Q) hpos).rank j : ℕ) = k := by
  unfold msComponentTransition preSliceToComponent_normalize preSliceToComponent
  exact preSliceToComponent_normalize_rank_surjective _ _ _ _ hk

/-- **The rank-`k` set exists at time `i ≥ 1` whenever `k` is below the
    arity** (the macro-state ranks are dense). -/
lemma rank_exists [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {i k : ℕ} (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    ∃ j : Fin (pipeSeq nba hne htotal w i).comp.arity,
      ((pipeSeq nba hne htotal w i).comp.rank j : ℕ) = k := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [pipeSeq_comp_succ nba hne htotal w i']
  exact msComponentTransition_rank_surjective nba ((pipeSeq nba hne htotal w i').comp) (w i') _ hk

/-- The index of the rank-`k` set at time `i` (det:1697). -/
noncomputable def rankIdx [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    Fin (pipeSeq nba hne htotal w i).comp.arity :=
  Classical.choose (rank_exists nba hne htotal w hi hk)

lemma rankIdx_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    ((pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hk) : ℕ)
      = k :=
  Classical.choose_spec (rank_exists nba hne htotal w hi hk)

/-- An infinite unmarked run-DAG path starting at `(i, j)` (det:1701–1702). -/
def BadFrom [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i j : ℕ) : Prop :=
  ∃ (p : ℕ → ℕ) (hp : ∀ t, p t < (pipeSeq nba hne htotal w (i + t)).comp.arity),
    p 0 = j
    ∧ (∀ t, dagEdge nba hne htotal w (i + t) ⟨p t, hp t⟩ ⟨p (t + 1), hp (t + 1)⟩)
    ∧ (∀ t, ¬ dagMarked nba hne htotal w (i + t) ⟨p t, hp t⟩ ⟨p (t + 1), hp (t + 1)⟩)

/-- The candidate set for the bad left neighbour: indices below `r_i` that
    start a bad path (det:1701). -/
noncomputable def goodLeftCand [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) : Finset ℕ :=
  (Finset.range ((rankIdx nba hne htotal w k i hi hk : Fin _) : ℕ)).filter
    (fun j => BadFrom nba hne htotal w i j)

/-- The bad left neighbour `l_i`: the maximal bad-path starting index below
    `r_i`, or `none` if no such index exists (det:1701–1703). -/
noncomputable def goodLeft [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) : Option ℕ :=
  if h : (goodLeftCand nba hne htotal w k i hi hk).Nonempty then
    some ((goodLeftCand nba hne htotal w k i hi hk).max' h)
  else none

lemma goodLeft_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) {l : ℕ}
    (hl : goodLeft nba hne htotal w k i hi hk = some l) :
    (goodLeftCand nba hne htotal w k i hi hk).Nonempty
    ∧ l ∈ goodLeftCand nba hne htotal w k i hi hk
    ∧ ∀ j ∈ goodLeftCand nba hne htotal w k i hi hk, j ≤ l := by
  unfold goodLeft at hl
  split at hl
  · rename_i h
    rw [Option.some.injEq] at hl
    subst hl
    exact ⟨h, Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
  · exact absurd hl (by simp)

lemma goodLeft_mem_bounds [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) {l j : ℕ}
    (hl : goodLeft nba hne htotal w k i hi hk = some l)
    (hj : j ∈ goodLeftCand nba hne htotal w k i hi hk) :
    j ≤ l :=
  (goodLeft_spec nba hne htotal w k i hi hk hl).2.2 j hj

lemma goodLeft_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) {l : ℕ}
    (hl : goodLeft nba hne htotal w k i hi hk = some l) :
    l < (rankIdx nba hne htotal w k i hi hk : Fin _) := by
  have hmem := (goodLeft_spec nba hne htotal w k i hi hk hl).2.1
  rw [goodLeftCand, Finset.mem_filter, Finset.mem_range] at hmem
  exact hmem.1

lemma goodLeft_bad [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) {l : ℕ}
    (hl : goodLeft nba hne htotal w k i hi hk = some l) :
    BadFrom nba hne htotal w i l := by
  have hmem := (goodLeft_spec nba hne htotal w k i hi hk hl).2.1
  rw [goodLeftCand, Finset.mem_filter] at hmem
  exact hmem.2

lemma goodLeft_none_iff [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    goodLeft nba hne htotal w k i hi hk = none
      ↔ goodLeftCand nba hne htotal w k i hi hk = ∅ := by
  unfold goodLeft
  by_cases h : (goodLeftCand nba hne htotal w k i hi hk).Nonempty
  · rw [dif_pos h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd h (by simp [hc])⟩
  · rw [dif_neg h]
    exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp h, fun _ => rfl⟩

/-- `good(i)`: the union of the sets from just right of the bad left
    neighbour up to the rank-k set (det:1704–1705). -/
def goodSet [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) : Set Q :=
  {q | ∃ j : Fin (pipeSeq nba hne htotal w i).comp.arity,
      (∀ l, goodLeft nba hne htotal w k i hi hk = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (rankIdx nba hne htotal w k i hi hk : Fin _)
      ∧ q ∈ (pipeSeq nba hne htotal w i).comp.sets j}

/-- (a) `good(i)` is nonempty — it contains the rank-k set (det:1856). -/
lemma goodSet_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    (goodSet nba hne htotal w k i hi hk).Nonempty := by
  obtain ⟨q, hq⟩ := ((pipeSeq nba hne htotal w i).comp).nonempty
    (rankIdx nba hne htotal w k i hi hk)
  refine ⟨q, rankIdx nba hne htotal w k i hi hk, ?_, le_rfl, hq⟩
  intro l hl
  exact goodLeft_lt nba hne htotal w k i hi hk hl

/-! ## E2 — the transition regime (after `i₀`)

The hypotheses extracted in E0, bundled: the rank-`k` set exists from `i₀`
on, no rank `< k` is ever active again, and `k` is never red. -/

structure Regime [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i₀ : ℕ) : Prop where
  /-- `i₀` is positive (the macro-state structure lemma needs `i ≥ 1`). -/
  hi₀ : 1 ≤ i₀
  /-- the rank-`k` set exists at every time `i ≥ i₀`. -/
  hlt : ∀ i ≥ i₀, k < (pipeSeq nba hne htotal w i).comp.arity
  /-- a fixed bound on `k`. -/
  hk_card : k < Fintype.card Q
  /-- no rank `< k` is active at any transition `i ≥ i₀`. -/
  hno_small : ∀ i ≥ i₀, ∀ r, r < k →
    r ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).green
      ∪ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red
  /-- `k` is never red at any transition `i ≥ i₀`. -/
  hk_nred : ∀ i ≥ i₀,
    k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red
  /-- `k` is infinitely often green (the acceptance witness). -/
  hgreen : ∃ᶠ i in atTop,
    k ∈ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).green

/-- **The dominating rank is active if any rank is** (from a disjunction
    witness). -/
lemma domRank_mem_green_or_red_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : ∃ r, r ∈ (prune ps).green ∪ (prune ps).red) :
    (prune ps).domRank ∈ (prune ps).green ∪ (prune ps).red := by
  simp only [prune] at h ⊢
  rcases h with ⟨r, hr⟩
  rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq] at hr
  rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq]
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  set A := G ++ R
  have hAne : A ≠ [] := by
    intro hnil
    rcases hr with hr | hr
    · have hmem : r ∈ A := List.mem_append_left _ hr
      rw [hnil] at hmem
      simp at hmem
    · have hmem : r ∈ A := List.mem_append_right _ hr
      rw [hnil] at hmem
      simp at hmem
  have hmem : List.minD (2 * Fintype.card Q + 1) A ∈ A := by
    cases hA : A with
    | nil => exact absurd hA hAne
    | cons x xs =>
      exact List.minD_mem (d := 2 * Fintype.card Q + 1) (x := x) xs
  rcases List.mem_append.mp hmem with hG | hR
  · exact Or.inl hG
  · exact Or.inr hR

/-- With no active rank at all, the dominating rank is the `A = ∅` default. -/
lemma domRank_eq_default_of_no_active (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : ∀ r, r ∉ (prune ps).green ∪ (prune ps).red) :
    (prune ps).domRank = 2 * Fintype.card Q + 1 := by
  simp only [prune, Set.mem_union, Set.mem_setOf_eq, not_or] at h ⊢
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  set A := G ++ R
  have hAe : A = [] := by
    by_contra hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
    rcases List.mem_append.mp hr with hG | hR
    · exact (h r).1 hG
    · exact (h r).2 hR
  show List.minD (2 * Fintype.card Q + 1) A = 2 * Fintype.card Q + 1
  rw [hAe]
  simp [List.minD]

/-- **The dominating rank is at least `k`** when no rank `< k` is active. -/
lemma le_domRank_of_not_active_below (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {k : ℕ} (hno : ∀ r, r < k → r ∉ (prune ps).green ∪ (prune ps).red)
    (hdef : k < 2 * Fintype.card Q + 1) :
    k ≤ (prune ps).domRank := by
  by_cases h : ∃ r, r ∈ (prune ps).green ∪ (prune ps).red
  · by_contra hlt
    exact hno _ (lt_of_not_ge hlt) (domRank_mem_green_or_red_of_nonempty ps h)
  · rw [domRank_eq_default_of_no_active ps (fun r => by
      by_contra hr
      exact h ⟨r, hr⟩)]
    omega

/-- **The rank-`k` set is never merged rightward** (det:1866–1870): at a
    transition with dominating rank `k' ≥ k` and no rank `< k` active, the
    merged group of the rank-`k` entry has no member at a larger position. -/
lemma MergeSpec.grp_lt_of_right {ps : PreSlice Q} {k' : ℕ} (σ : MergeSpec ps k')
    {k : ℕ} (hk_le : k ≤ k') {p : Fin ps.length}
    (hp : (ps[p]'p.isLt).r = k) :
    ∀ j : Fin ps.length, (p : ℕ) < (j : ℕ) → σ.grp p < σ.grp j := by
  intro j hpj
  have hne : σ.grp j ≠ σ.grp p := by
    by_cases hkk : k = k'
    · subst hkk
      exact σ.eq_k_right p hp j hpj
    · have hlt : k < k' := lt_of_le_of_ne hk_le hkk
      intro heq
      have hsingle := σ.lt_k_single p (by rw [hp]; exact hlt) j heq
      omega
  have hmono := σ.mono p j (le_of_lt hpj)
  omega

/-- **The rank-`k` right child is in the step pre-slice** (the k-set's
    lineage marker). -/
lemma rightChild_k_mem_step [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity) :
    (⟨rightChild nba ((pipeSeq nba hne htotal w i).comp)
        (rankIdx nba hne htotal w k i hi hklt) (w i), k⟩ : PreEntry Q)
      ∈ step nba ((pipeSeq nba hne htotal w i).comp) (w i) := by
  have hb : 2 * ((rankIdx nba hne htotal w k i hi hklt : Fin _) : ℕ) + 1
      < (step nba ((pipeSeq nba hne htotal w i).comp) (w i)).length := by
    rw [step_length]
    have := (rankIdx nba hne htotal w k i hi hklt).isLt
    omega
  have hentry : (⟨rightChild nba ((pipeSeq nba hne htotal w i).comp)
        (rankIdx nba hne htotal w k i hi hklt) (w i), k⟩ : PreEntry Q)
      = (step nba ((pipeSeq nba hne htotal w i).comp) (w i))[
          2 * ((rankIdx nba hne htotal w k i hi hklt : Fin _) : ℕ) + 1]'hb := by
    rw [step_entry_rightChild nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (rankIdx nba hne htotal w k i hi hklt) hb]
    exact congrArg (fun r => (⟨rightChild nba ((pipeSeq nba hne htotal w i).comp)
      (rankIdx nba hne htotal w k i hi hklt) (w i), r⟩ : PreEntry Q))
      (rankIdx_spec nba hne htotal w k i hi hklt).symm
  rw [hentry]
  exact List.getElem_mem hb

/-- `k` occurs among the step's ranks. -/
lemma k_mem_imgAlphaHat [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity) :
    k ∈ (pruneWalk (step nba ((pipeSeq nba hne htotal w i).comp) (w i))
      none [] ⟨[], [], []⟩).imgAlphaHat :=
  imgAlphaHat_mem_of_mem _ _ (rightChild_k_mem_step nba hne htotal w hi hklt)

/-- `k` survives the prune whenever it is not red. -/
lemma k_mem_pruned [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red) :
    ∃ e ∈ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice, e.r = k := by
  by_contra hcon
  apply hnred
  simp only [prune] at hcon ⊢
  rw [Set.mem_setOf_eq, List.mem_filter]
  refine ⟨k_mem_imgAlphaHat nba hne htotal w hi hklt, ?_⟩
  rw [decide_eq_true_iff]
  intro hmemT
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmemT
  exact hcon (by
    have : e ∈ (pruneWalk (step nba ((pipeSeq nba hne htotal w i).comp) (w i))
        none [] ⟨[], [], []⟩).sliceRev.reverse := he
    exact ⟨e, this, her⟩)

/-- The pruned position of the rank-`k` entry exists (whenever `k` is not
    red). -/
lemma kSlot_exists [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red) :
    ∃ p : Fin ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice).length,
      ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.get p).r = k := by
  obtain ⟨e, he, her⟩ := k_mem_pruned nba hne htotal w hi hklt hnred
  obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp he
  refine ⟨⟨p, hp⟩, ?_⟩
  rw [List.get_eq_getElem, hpe]
  exact her

/-- The pruned position of the rank-`k` set (the slot that carries the
    lineage through `prune`). -/
noncomputable def kSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red) :
    Fin ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice).length :=
  Classical.choose (kSlot_exists nba hne htotal w hi hklt hnred)

lemma kSlot_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red) :
    ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.get
      (kSlot nba hne htotal w hi hklt hnred)).r = k :=
  Classical.choose_spec (kSlot_exists nba hne htotal w hi hklt hnred)

/-- **The left subtree boundary of the rank-`k` set has rank `< k`** (the
    thesis's `lsibling` fact, det:1880–1885): positions strictly left of the
    k-set can only share the boundary if their rank is `≤ k`, and ranks are
    distinct. -/
lemma leftBound_rank_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    {j : Fin (pipeSeq nba hne htotal w i).comp.arity}
    (hj : (pipeSeq nba hne htotal w i).comp.leftBound
      (rankIdx nba hne htotal w k i hi hklt) = some j) :
    ((pipeSeq nba hne htotal w i).comp.rank j : ℕ) < k := by
  unfold Component.leftBound at hj
  by_cases h : ∃ j' : Fin (pipeSeq nba hne htotal w i).comp.arity,
      (j' : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) ∧
      (pipeSeq nba hne htotal w i).comp.rank j' ≤
        (pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hklt) ∧
      ∀ k' : Fin (pipeSeq nba hne htotal w i).comp.arity,
        (j' : ℕ) < (k' : ℕ) → (k' : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) →
        (pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hklt) <
          (pipeSeq nba hne htotal w i).comp.rank k'
  · rw [dif_pos h] at hj
    rw [Option.some.injEq] at hj
    obtain hspec := h.choose_spec
    rw [show h.choose = j from hj] at hspec
    have hle : (((pipeSeq nba hne htotal w i).comp.rank j : Fin _) : ℕ)
        ≤ ((pipeSeq nba hne htotal w i).comp.rank
            (rankIdx nba hne htotal w k i hi hklt) : ℕ) :=
      Fin.le_def.mp hspec.2.1
    rw [rankIdx_spec nba hne htotal w k i hi hklt] at hle
    by_contra hcon
    push_neg at hcon
    have hval : (((pipeSeq nba hne htotal w i).comp.rank j : Fin _) : ℕ) = k :=
      le_antisymm hle hcon
    have hjeq : j = rankIdx nba hne htotal w k i hi hklt :=
      ((pipeSeq nba hne htotal w i).comp).rank_injective
        (Fin.ext (hval.trans (rankIdx_spec nba hne htotal w k i hi hklt).symm))
    exact absurd hjeq (ne_of_lt hspec.1)
  · rw [dif_neg h] at hj
    simp at hj

/-- **Leading empties are dropped:** if every entry before `e_b` is empty,
    `e_b` itself is empty, and no later entry carries `e_b`'s rank, then
    `e_b`'s rank is not the rank of any surviving entry. -/
lemma pruneWalk_leading_rank_not_mem (front back : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e_b : PreEntry Q)
    (hfront : ∀ x ∈ front, ¬ x.s.Nonempty)
    (hne_b : ¬ e_b.s.Nonempty)
    (hback : ∀ e ∈ back, e.r ≠ e_b.r) :
    e_b.r ∉ (pruneWalk (front ++ e_b :: back) none [] ⟨[], [], []⟩).sliceRev.map (·.r) := by
  -- phase 1: fold the leading empties into the trailing
  have hfold : ∀ (front : PreSlice Q) (tr0 : List ℕ) (ac0 : PruneWalkResult Q),
      (∀ x ∈ front, ¬ x.s.Nonempty) →
      pruneWalk (front ++ e_b :: back) none tr0 ac0
        = pruneWalk (e_b :: back) none ((front.map (·.r)).reverse ++ tr0)
            { ac0 with
              ranksAtEmpty := (front.map (·.r)).reverse ++ ac0.ranksAtEmpty,
              imgAlphaHat := (front.map (·.r)).reverse ++ ac0.imgAlphaHat } := by
    intro front
    induction front with
    | nil => intro tr0 ac0 _; rfl
    | cons f rest ih =>
      intro tr0 ac0 hf
      have hf' : ∀ x ∈ rest, ¬ x.s.Nonempty :=
        fun x hx => hf x (List.mem_cons_of_mem _ hx)
      have hf0 : ¬ f.s.Nonempty := hf f List.mem_cons_self
      simp only [List.cons_append, pruneWalk, if_neg hf0]
      rw [ih (f.r :: tr0) { ac0 with ranksAtEmpty := f.r :: ac0.ranksAtEmpty, imgAlphaHat := f.r :: ac0.imgAlphaHat } hf']
      simp only [List.map_cons, List.reverse_cons, List.cons_append, List.nil_append,
        List.append_assoc]
      rfl
  rw [hfold front [] ⟨[], [], []⟩ hfront]
  simp only [pruneWalk, if_neg hne_b]
  -- phase 2: the walk over `back` never emits `e_b.r`
  have key : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      (∀ x ∈ ac.sliceRev, x.r ≠ e_b.r) →
      (∀ h, held = some h → h.r ≠ e_b.r) →
      (∀ h, held = some h → e_b.r ∉ tr) →
      (∀ e ∈ l, e.r ≠ e_b.r) →
      ∀ x ∈ (pruneWalk l held tr ac).sliceRev, x.r ≠ e_b.r := by
    intro l
    induction l with
    | nil =>
      intro held tr ac hacc hhr htr hl x hx
      cases held with
      | none =>
        simp only [pruneWalk] at hx
        exact hacc x hx
      | some h =>
        simp only [pruneWalk] at hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]
          show List.minD h.r (h.r :: tr) ≠ e_b.r
          intro heq
          have hmem : e_b.r ∈ h.r :: tr := by
            have hminor := List.minD_mem (d := h.r) (x := h.r) tr
            rwa [heq] at hminor
          rcases List.mem_cons.mp hmem with heq' | htr'
          · exact hhr h rfl heq'.symm
          · exact htr h rfl htr'
        · exact hacc x hx
    | cons e rest ih =>
      intro held tr ac hacc hhr htr hl x hx
      have hne_e : e.r ≠ e_b.r := hl e List.mem_cons_self
      have hl' : ∀ e' ∈ rest, e'.r ≠ e_b.r :=
        fun e' he' => hl e' (List.mem_cons_of_mem _ he')
      by_cases hes : e.s.Nonempty
      · cases held with
        | none =>
          simp only [pruneWalk, if_pos hes] at hx
          exact ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat } hacc
            (fun h hh => by
              have heq : h = e := by
                injection hh with h1
                exact h1.symm
              rw [heq]; exact hne_e)
            (fun h _ => List.not_mem_nil) hl' x hx
        | some h₀ =>
          simp only [pruneWalk, if_pos hes] at hx
          refine ih (some e) []
            { ac with sliceRev := ⟨h₀.s, List.minD h₀.r (h₀.r :: tr)⟩ :: ac.sliceRev,
                      imgAlphaHat := e.r :: ac.imgAlphaHat } ?_ ?_
            (fun h _ => List.not_mem_nil) hl' x hx
          · intro y hy
            rcases List.mem_cons.mp hy with hy | hy
            · rw [hy]
              show List.minD h₀.r (h₀.r :: tr) ≠ e_b.r
              intro heq
              have hmem : e_b.r ∈ h₀.r :: tr := by
                have hminor := List.minD_mem (d := h₀.r) (x := h₀.r) tr
                rwa [heq] at hminor
              rcases List.mem_cons.mp hmem with heq' | htr'
              · exact hhr h₀ rfl heq'.symm
              · exact htr h₀ rfl htr'
            · exact hacc y hy
          · intro h hh
            have heq : h = e := by
              injection hh with h1
              exact h1.symm
            rw [heq]; exact hne_e
      · cases held with
        | none =>
          simp only [pruneWalk, if_neg hes] at hx
          exact ih none (e.r :: tr)
            { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty,
                      imgAlphaHat := e.r :: ac.imgAlphaHat } hacc
            (fun h hh => nomatch hh) (fun h hh => nomatch hh) hl' x hx
        | some h₀ =>
          simp only [pruneWalk, if_neg hes] at hx
          refine ih (some h₀) (e.r :: tr)
            { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty,
                      imgAlphaHat := e.r :: ac.imgAlphaHat } hacc ?_ ?_ hl' x hx
          · intro h hh
            have heq : h = h₀ := by
              injection hh with h1
              exact h1.symm
            rw [heq]; exact hhr h₀ rfl
          · intro h hh
            intro hmem
            rcases List.mem_cons.mp hmem with heq' | ht
            · exact hne_e heq'.symm
            · exact htr h₀ rfl ht
  have hkey := key back none (e_b.r :: ((front.map (·.r)).reverse ++ []))
    { sliceRev := [], ranksAtEmpty := e_b.r :: ((front.map (·.r)).reverse ++ []),
      imgAlphaHat := e_b.r :: ((front.map (·.r)).reverse ++ []) }
    (by simp) (fun h hh => nomatch hh) (fun h hh => nomatch hh) hback
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨x, hx, hxr⟩ := hmem
  exact hkey x hx hxr

/-- **If the rank-`k` pre-position is empty, some earlier entry is
    nonempty** (the rank would otherwise be dropped as a leading empty). -/
lemma exists_nonempty_before_of_rank_k_empty [Fintype Q] {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    {k : ℕ} {p : ℕ} (hp : p < (step nba c x).length)
    (hpr : ((step nba c x)[p]'hp).r = k)
    (hne : ¬ ((step nba c x)[p]'hp).s.Nonempty)
    (hsurv : k ∈ ((prune (step nba c x)).slice.map (·.r))) :
    ∃ h, h < p ∧ ∃ hh : h < (step nba c x).length,
      ((step nba c x)[h]'hh).s.Nonempty := by
  by_contra hcon
  set ps := step nba c x with hps
  -- all entries before `p` are empty
  have hfront : ∀ y ∈ ps.take p, ¬ y.s.Nonempty := by
    intro y hy
    rw [List.mem_take_iff_getElem] at hy
    obtain ⟨j, hj, hje⟩ := hy
    rw [← hje]
    intro hne'
    exact hcon ⟨j, by omega, (by omega : j < ps.length), hne'⟩
  -- no later entry carries rank `k` (step ranks are nodup)
  have hpair0 := List.pairwise_iff_getElem.mp
    (show (ps.map (·.r)).Pairwise (· ≠ ·) from step_ranks_nodup_gen nba c x)
  have hpair : ∀ i j (hi : i < ps.length) (hj : j < ps.length), i < j →
      (ps[i]'hi).r ≠ (ps[j]'hj).r := by
    intro i j hi hj hij
    have hlen : (ps.map (·.r)).length = ps.length := List.length_map ..
    have := hpair0 i j (hlen ▸ hi) (hlen ▸ hj) hij
    rwa [List.getElem_map, List.getElem_map] at this
  have hback : ∀ y ∈ ps.drop (p + 1), y.r ≠ k := by
    intro y hy
    obtain ⟨j, hmj, hje⟩ := List.mem_drop_iff_getElem.mp hy
    rw [← hje]
    intro heq
    have hjlen : p + 1 + j < ps.length := by omega
    rcases Nat.lt_or_gt_of_ne (by omega : p ≠ p + 1 + j) with hlt | hgt
    · exact hpair p (p + 1 + j) hp hjlen hlt (by rw [hpr, heq])
    · exact hpair (p + 1 + j) p hjlen hp hgt (by rw [heq, hpr])
  -- decompose and apply the leading-drops lemma
  have hdec : ps = ps.take p ++ ps[p]'hp :: ps.drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop p ps]
    rw [List.drop_eq_getElem_cons hp]
  have hlead := pruneWalk_leading_rank_not_mem (ps.take p) (ps.drop (p + 1))
    (ps[p]'hp) hfront hne (fun y hy => by rw [hpr]; exact hback y hy)
  rw [← hdec] at hlead
  refine hlead (by
    rw [hpr]
    simpa only [prune, List.map_reverse, List.mem_reverse] using hsurv)

/-- **Slice set-uniqueness:** two positions in the pruned slice whose
    (nonempty) sets agree are the same position (disjointness). -/
lemma prune_slice_pos_eq_of_set_eq (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {p₁ p₂ : ℕ} (h₁ : p₁ < (prune ps).slice.length)
    (h₂ : p₂ < (prune ps).slice.length)
    (hset : ((prune ps).slice[p₁]'h₁).s = ((prune ps).slice[p₂]'h₂).s) :
    p₁ = p₂ := by
  by_contra hne
  have hpair := prune_slice_pairwise_disjoint ps hpw
  have hget1 : (List.get (prune ps).slice ⟨p₁, h₁⟩).s = ((prune ps).slice[p₁]'h₁).s := by
    rw [List.get_eq_getElem]
  have hget2 : (List.get (prune ps).slice ⟨p₂, h₂⟩).s = ((prune ps).slice[p₂]'h₂).s := by
    rw [List.get_eq_getElem]
  have hne1 : (((prune ps).slice[p₁]'h₁).s).Nonempty :=
    prune_keeps_nonempty ps _ (List.getElem_mem h₁)
  have hne2 : (((prune ps).slice[p₂]'h₂).s).Nonempty :=
    prune_keeps_nonempty ps _ (List.getElem_mem h₂)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdisj : Disjoint (((prune ps).slice[p₁]'h₁).s) (((prune ps).slice[p₂]'h₂).s) := by
      have hd := List.pairwise_iff_get.mp hpair ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ hlt
      rwa [hget1, hget2] at hd
    rw [hset] at hdisj
    obtain ⟨q, hq⟩ := hne1
    exact Set.disjoint_left.mp hdisj (hset ▸ hq) (hset ▸ hq)
  · have hdisj : Disjoint (((prune ps).slice[p₂]'h₂).s) (((prune ps).slice[p₁]'h₁).s) := by
      have hd := List.pairwise_iff_get.mp hpair ⟨p₂, h₂⟩ ⟨p₁, h₁⟩ hgt
      rwa [hget2, hget1] at hd
    rw [← hset] at hdisj
    obtain ⟨q, hq⟩ := hne2
    exact Set.disjoint_left.mp hdisj (hset.symm ▸ hq) (hset.symm ▸ hq)

/-- **Slice rank-uniqueness:** two positions in the pruned step-slice with the
    same rank are the same position (surviving ranks are distinct). -/
lemma prune_step_pos_eq_of_rank_eq [Fintype Q] {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {p₁ p₂ : ℕ} (h₁ : p₁ < (prune (step nba c x)).slice.length)
    (h₂ : p₂ < (prune (step nba c x)).slice.length)
    (hrank : ((prune (step nba c x)).slice[p₁]'h₁).r
      = ((prune (step nba c x)).slice[p₂]'h₂).r) :
    p₁ = p₂ := by
  by_contra hne
  exact prune_slice_rank_ne nba c x p₁ p₂ h₁ h₂ hne hrank

/-- **The `q`-th filtered nonempty entry and its original position:** if `q`
    ranges over the nonempty entries, there is an original position `i`
    carrying exactly `q` nonempty entries before it, and `ps[i]` is that
    filtered entry. -/
lemma exists_source_of_filter_getElem [Fintype Q]
    (ps : PreSlice Q) :
    ∀ (q : ℕ) (hq : q < (ps.filter (·.s.Nonempty)).length),
      ∃ (i : ℕ) (hi : i < ps.length),
        ((ps.take i).filter (·.s.Nonempty)).length = q
        ∧ (ps.get ⟨i, hi⟩).s.Nonempty
        ∧ ps.get ⟨i, hi⟩ = (ps.filter (·.s.Nonempty)).get ⟨q, hq⟩ := by
  induction ps with
  | nil => intro q hq; simp at hq
  | cons e rest ih =>
    intro q hq
    by_cases he : e.s.Nonempty
    · have hfil : (e :: rest).filter (·.s.Nonempty)
          = e :: (rest.filter (·.s.Nonempty)) := by
        simp only [List.filter_cons, decide_eq_true_iff.mpr he, if_pos]
      cases q with
      | zero =>
        refine ⟨0, by simp, by simp, he, ?_⟩
        exact (List.get_of_eq hfil ⟨0, hq⟩).symm
      | succ q' =>
        have hq0 : q' + 1 < ((e :: rest).filter (·.s.Nonempty)).length := hq
        rw [hfil, List.length_cons] at hq
        have hq' : q' < (rest.filter (·.s.Nonempty)).length := by omega
        obtain ⟨i, hi, hcount, hnes, hentry⟩ := ih q' hq'
        refine ⟨i + 1, by simp; omega, ?_, hnes, ?_⟩
        · rw [List.take_succ_cons, List.filter_cons_of_pos
            (p := fun x => decide x.s.Nonempty) (a := e) (l := List.take i rest)
            (decide_eq_true_iff.mpr he), List.length_cons]
          omega
        · show (e :: rest).get ⟨i + 1, _⟩
            = ((e :: rest).filter (·.s.Nonempty)).get ⟨q' + 1, hq0⟩
          rw [List.get_of_eq hfil ⟨q' + 1, hq0⟩]
          simp only [List.get_cons_succ]
          exact hentry
    · have hfil : (e :: rest).filter (·.s.Nonempty)
          = rest.filter (·.s.Nonempty) := by
        simp only [List.filter_cons, decide_eq_false_iff_not.mpr he, if_neg,
          Bool.false_eq_true, if_false]
      have hq0 : q < ((e :: rest).filter (·.s.Nonempty)).length := hq
      rw [hfil] at hq
      obtain ⟨i, hi, hcount, hnes, hentry⟩ := ih q hq
      refine ⟨i + 1, by simp; omega, ?_, hnes, ?_⟩
      · rw [List.take_succ_cons, List.filter_cons_of_neg
          (p := fun x => decide x.s.Nonempty) (a := e) (l := List.take i rest)
          (by
            intro hc
            rw [decide_eq_false_iff_not.mpr he] at hc
            exact Bool.false_ne_true hc)]
        omega
      · show (e :: rest).get ⟨i + 1, _⟩
          = ((e :: rest).filter (·.s.Nonempty)).get ⟨q, hq0⟩
        rw [List.get_of_eq hfil ⟨q, hq0⟩]
        simp only [List.get_cons_succ]
        exact hentry

/-- **Every pruned-slice entry has a nonempty source at position `i`, whose
    take-filter count is the entry's slice position, with the same set.** -/
lemma slice_source_count [Fintype Q] (ps : PreSlice Q)
    (q : ℕ) (hq : q < (prune ps).slice.length) :
    ∃ (i : ℕ) (hi : i < ps.length),
      (ps.get ⟨i, hi⟩).s.Nonempty
      ∧ (ps.get ⟨i, hi⟩).s = ((prune ps).slice.get ⟨q, hq⟩).s
      ∧ ((ps.take i).filter (·.s.Nonempty)).length = q := by
  -- the slice's sets are the filtered nonempty sets
  have hsets : (prune ps).slice.map (·.s) = (ps.filter (·.s.Nonempty)).map (·.s) := by
    have h := pruneWalk_sets_spec (Q := Q) ps none [] ⟨[], [], []⟩
    simpa only [prune, List.reverse_nil, List.nil_append, Option.toList_none,
      List.map_nil] using h
  have hlen : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
    have := congrArg List.length hsets
    simpa only [List.length_map] using this
  have hq' : q < (ps.filter (·.s.Nonempty)).length := hlen ▸ hq
  -- get-level equality of the sets
  have hget : ((prune ps).slice.get ⟨q, hq⟩).s
      = ((ps.filter (·.s.Nonempty)).get ⟨q, hq'⟩).s := by
    have h1 : ((prune ps).slice.get ⟨q, hq⟩).s
        = ((prune ps).slice.map (·.s)).get ⟨q, by simpa only [List.length_map] using hq⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]
    have h2 : ((ps.filter (·.s.Nonempty)).get ⟨q, hq'⟩).s
        = ((ps.filter (·.s.Nonempty)).map (·.s)).get
            ⟨q, by simpa only [List.length_map] using hq'⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]
    have hmid := List.get_of_eq hsets
      ⟨q, by simpa only [List.length_map] using hq⟩
    exact h1.trans (hmid.trans h2.symm)
  obtain ⟨i, hi, hcount, hnes, hentry⟩ :=
    exists_source_of_filter_getElem ps q hq'
  refine ⟨i, hi, hnes, ?_, hcount⟩
  rw [hentry]
  exact hget.symm

/-- **The emission of a held entry:** walking a block of empties followed by
    a trigger, the held entry is emitted with rank
    `minD h.r (h.r :: block-ranks)` and its set. -/
lemma pruneWalk_held_emission (block rest : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : PreEntry Q) (ac : PruneWalkResult Q)
    (hblock : ∀ e ∈ block, ¬ e.s.Nonempty)
    (hrest : rest = [] ∨ ∃ (e : PreEntry Q) (rest' : PreSlice Q),
      rest = e :: rest' ∧ e.s.Nonempty) :
    ∃ (e_out : PreEntry Q),
      e_out ∈ (pruneWalk (block ++ rest) (some h) [] ac).sliceRev.reverse
      ∧ e_out.s = h.s
      ∧ e_out.r = List.minD h.r (h.r :: (block.map (·.r)).reverse) := by
  have hfold := pruneWalk_empties_fold h block rest [] ac hblock
  rw [hfold]
  rcases hrest with rfl | ⟨e, rest', rfl, hne⟩
  · -- end of list: the emission closes the walk
    refine ⟨⟨h.s, List.minD h.r (h.r :: (block.map (·.r)).reverse)⟩, ?_, rfl, rfl⟩
    simp only [pruneWalk, List.append_nil]
    exact List.mem_reverse.mpr List.mem_cons_self
  · -- the trigger emits the held, then holds the trigger
    refine ⟨⟨h.s, List.minD h.r (h.r :: (block.map (·.r)).reverse)⟩, ?_, rfl, rfl⟩
    simp only [pruneWalk, if_pos hne, List.append_nil]
    exact List.mem_reverse.mpr (sliceRev_subset_pruneWalk _ _ _ _ List.mem_cons_self)

/-- **A prefix ending in a nonempty leaves that entry held with empty
    trailing** (the state before the suffix is reached). -/
lemma pruneWalk_append_cons_nonempty (front : PreSlice Q) (e : PreEntry Q)
    (rest : PreSlice Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q)
    (hne : e.s.Nonempty) :
    ∃ acc', pruneWalk (front ++ e :: rest) held tr ac
      = pruneWalk rest (some e) [] acc' := by
  induction front generalizing held tr ac with
  | nil =>
    simp only [List.nil_append, pruneWalk]
    rw [if_pos hne]
    cases held with
    | none => exact ⟨_, rfl⟩
    | some h => exact ⟨_, rfl⟩
  | cons f front' ih =>
    simp only [List.cons_append, pruneWalk]
    by_cases hf : f.s.Nonempty
    · rw [if_pos hf]
      cases held with
      | none =>
        exact ih (some f) [] { ac with imgAlphaHat := f.r :: ac.imgAlphaHat }
      | some h =>
        exact ih (some f) []
          { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                    imgAlphaHat := f.r :: ac.imgAlphaHat }
    · rw [if_neg hf]
      exact ih held (f.r :: tr)
        { ac with ranksAtEmpty := f.r :: ac.ranksAtEmpty,
                  imgAlphaHat := f.r :: ac.imgAlphaHat }

/-- Members of `takeWhile p` satisfy `p` (Bool form). -/
lemma mem_takeWhile_eq_true {α : Type*} {l : List α} {p : α → Bool} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i hp
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hp
      · exact ih hx'
    · exact absurd hx (by simp)

/-- The `n`-th element of `takeWhile p l` is the `n`-th element of `l`. -/
lemma takeWhile_getElem_drop {α : Type*} {l : List α} {p : α → Bool} {n : ℕ}
    (hn : n < (l.takeWhile p).length) :
    (l.takeWhile p)[n]'hn
      = l[n]'(Nat.lt_of_lt_of_le hn (List.takeWhile_sublist p).length_le) := by
  have hlen : (l.takeWhile p).length = (l.take (l.findIdx (fun a => !p a))).length := by
    rw [List.takeWhile_eq_take_findIdx_not]
  calc (l.takeWhile p)[n]'hn
      = (l.take (l.findIdx (fun a => !p a)))[n]'(hlen ▸ hn) :=
        List.getElem_of_eq List.takeWhile_eq_take_findIdx_not hn
    _ = l[n]'(Nat.lt_of_lt_of_le (hlen ▸ hn) (by simp)) :=
        List.getElem_take

/-- **The rank-emission span is an all-empty block:** if the pruned entry at
    the take-count of a nonempty `ps[i]` has rank different from `ps[i].r`,
    then the rank comes from an empty entry `ps[j]` (`i < j`), and every
    position strictly between `i` and `j` is empty (the emission consolidates
    exactly the contiguous empty block after the source). -/
lemma slice_rank_source_span [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (i : ℕ) (hi : i < ps.length)
    (hne : (ps.get ⟨i, hi⟩).s.Nonempty)
    (q : ℕ) (hq : q < (prune ps).slice.length)
    (hcount : ((ps.take i).filter (·.s.Nonempty)).length = q)
    (hsets : ((prune ps).slice.get ⟨q, hq⟩).s = (ps.get ⟨i, hi⟩).s) :
    ((prune ps).slice.get ⟨q, hq⟩).r = (ps.get ⟨i, hi⟩).r
    ∨ ∃ (j : ℕ) (hj : j < ps.length),
        i < j ∧ ¬ (ps.get ⟨j, hj⟩).s.Nonempty
        ∧ (ps.get ⟨j, hj⟩).r = ((prune ps).slice.get ⟨q, hq⟩).r
        ∧ ∀ (m : ℕ) (hm : m < ps.length), i < m → m < j →
            ¬ (ps.get ⟨m, hm⟩).s.Nonempty := by
  -- the prefix ending at `i` leaves `ps[i]` held
  have hdec : ps = ps.take i ++ (ps.get ⟨i, hi⟩ :: ps.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) ps]
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    simp only [List.cons_append, List.append_assoc]
    rfl
  obtain ⟨acc', hacc⟩ := pruneWalk_append_cons_nonempty (ps.take i)
    (ps.get ⟨i, hi⟩) (ps.drop (i + 1)) none [] ⟨[], [], []⟩ hne
  -- the empty block after `i` and the trigger
  set p : PreEntry Q → Bool := fun e => decide (¬ e.s.Nonempty) with hpdef
  have htak : (ps.drop (i + 1)).takeWhile p ++ (ps.drop (i + 1)).dropWhile p
      = ps.drop (i + 1) := List.takeWhile_append_dropWhile
  have hblock : ∀ e ∈ (ps.drop (i + 1)).takeWhile p, ¬ e.s.Nonempty := by
    intro e he
    have h1 : p e = true := mem_takeWhile_eq_true he
    rw [hpdef] at h1
    exact decide_eq_true_iff.mp (by simpa using h1)
  have hrest : (ps.drop (i + 1)).dropWhile p = []
      ∨ ∃ (e : PreEntry Q) (rest' : PreSlice Q),
          (ps.drop (i + 1)).dropWhile p = e :: rest' ∧ e.s.Nonempty := by
    rcases hhead : (ps.drop (i + 1)).dropWhile p with _ | ⟨e, rest'⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨e, rest', rfl, ?_⟩
      have h1 := List.head?_dropWhile_not p (ps.drop (i + 1))
      rw [hhead] at h1
      simp only [List.head?_cons] at h1
      rw [hpdef] at h1
      change decide (¬ e.s.Nonempty) = false at h1
      exact not_not.mp (decide_eq_false_iff_not.mp h1)
  -- the emission of `ps[i]`
  have hem := pruneWalk_held_emission ((ps.drop (i + 1)).takeWhile p)
    ((ps.drop (i + 1)).dropWhile p) (ps.get ⟨i, hi⟩) acc' hblock hrest
  obtain ⟨e_out, hmem, hset, hrank⟩ := hem
  have hmem' : e_out ∈ (prune ps).slice := by
    show e_out ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse
    rw [hdec, hacc, ← htak]
    exact hmem
  -- identify the slice entry with the emission by its set
  obtain ⟨p₀, hp₀, hpe₀⟩ := List.mem_iff_getElem.mp hmem'
  have hseteq : ((prune ps).slice.get ⟨p₀, hp₀⟩).s = ((prune ps).slice.get ⟨q, hq⟩).s := by
    have h1 : ((prune ps).slice.get ⟨p₀, hp₀⟩).s = e_out.s := congrArg (fun e => e.s) hpe₀
    rw [h1, hset, hsets]
  have hp₀q : p₀ = q := prune_slice_pos_eq_of_set_eq ps hpw hp₀ hq hseteq
  have hqe : (prune ps).slice.get ⟨q, hq⟩ = e_out := by
    subst hp₀q
    exact hpe₀
  have hrankq : ((prune ps).slice.get ⟨q, hq⟩).r
      = List.minD (ps.get ⟨i, hi⟩).r
          ((ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse) := by
    rw [hqe]
    exact hrank
  -- the minD is the held rank or a block rank
  have hmem_min : List.minD (ps.get ⟨i, hi⟩).r
      ((ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse)
      ∈ (ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse :=
    List.minD_mem ..
  rcases List.mem_cons.mp hmem_min with heq | hmemr
  · exact Or.inl (by rw [hrankq, heq])
  · rw [List.mem_reverse] at hmemr
    obtain ⟨eb, heb, hebr⟩ := List.mem_map.mp hmemr
    -- `eb` sits in the block; find its index
    obtain ⟨n, hn, hnget⟩ := List.mem_iff_getElem.mp heb
    have hblen : ((ps.drop (i + 1)).takeWhile p).length ≤ (ps.drop (i + 1)).length :=
      (List.takeWhile_sublist p).length_le
    have hnlen : n < (ps.drop (i + 1)).length := lt_of_lt_of_le hn hblen
    have hdropn : (ps.drop (i + 1))[n]'hnlen = eb :=
      (takeWhile_getElem_drop (l := ps.drop (i + 1)) (p := p) hn).symm.trans hnget
    have hjlen : i + 1 + n < ps.length := by
      rw [List.length_drop] at hnlen
      omega
    have hpsn : ps.get ⟨i + 1 + n, hjlen⟩ = eb := by
      rw [List.get_eq_getElem]
      change ps[(i + 1) + n] = eb
      rw [List.getElem_drop']
      exact hdropn
    refine Or.inr ⟨i + 1 + n, hjlen, by omega, ?_, ?_, ?_⟩
    · -- the entry is empty
      rw [hpsn]
      exact hblock eb heb
    · -- its rank is the slice rank
      rw [hpsn]
      exact hebr.trans hrankq.symm
    · -- every position in between is empty
      intro m hm hmlt hmltj
      obtain ⟨m', rfl⟩ : ∃ m', m = i + 1 + m' := ⟨m - (i + 1), by omega⟩
      have hm'lt : m' < n := by omega
      have hm'block : m' < ((ps.drop (i + 1)).takeWhile p).length := lt_trans hm'lt hn
      have hdropm' : (ps.drop (i + 1))[m']'(lt_of_lt_of_le hm'block hblen)
          = ((ps.drop (i + 1)).takeWhile p)[m']'hm'block :=
        (takeWhile_getElem_drop (l := ps.drop (i + 1)) (p := p) hm'block).symm
      have hpsm : ps[i + 1 + m']'hm
          = (ps.drop (i + 1))[m']'(lt_of_lt_of_le hm'block hblen) := by
        rw [List.getElem_drop']
      rw [List.get_eq_getElem]
      change ¬ (ps[(i + 1) + m']'hm).s.Nonempty
      rw [hpsm, hdropm']
      exact hblock _ (List.getElem_mem hm'block)

/-- **Rank sources:** the pruned entry at the take-count of a nonempty
    `ps[i]` has rank either `ps[i].r` itself or the rank of an EMPTY entry
    strictly after `i` (consolidated from the following empty block). -/
lemma slice_rank_source [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (i : ℕ) (hi : i < ps.length)
    (hne : (ps.get ⟨i, hi⟩).s.Nonempty)
    (q : ℕ) (hq : q < (prune ps).slice.length)
    (hcount : ((ps.take i).filter (·.s.Nonempty)).length = q)
    (hsets : ((prune ps).slice.get ⟨q, hq⟩).s = (ps.get ⟨i, hi⟩).s) :
    ((prune ps).slice.get ⟨q, hq⟩).r = (ps.get ⟨i, hi⟩).r
    ∨ ∃ (j : ℕ) (hj : j < ps.length), i < j ∧ ¬ (ps.get ⟨j, hj⟩).s.Nonempty
        ∧ (ps.get ⟨j, hj⟩).r = ((prune ps).slice.get ⟨q, hq⟩).r := by
  rcases slice_rank_source_span ps hpw i hi hne q hq hcount hsets with
    h | ⟨j, hj, hij, he, hr, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hj, hij, he, hr⟩

/-- **The k-slot's source sits at or before the rank-`k` pre-position**, and
    the k-slot position is that source's take-count. -/
lemma kSlot_source_le [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k) :
    ∃ (i : ℕ) (hi : i < ps.length),
      (ps.get ⟨i, hi⟩).s.Nonempty
      ∧ i ≤ p_k
      ∧ kSlot = ((ps.take i).filter (·.s.Nonempty)).length := by
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := slice_source_count ps kSlot hq
  have hsrc := slice_rank_source ps hpw i hi hne_i kSlot hq hcount hsets.symm
  rcases hsrc with hrr | ⟨j, hj, hij, _, hrj⟩
  · have hri : (ps.get ⟨i, hi⟩).r = k := hrr.symm.trans hslot
    have hik : i = p_k := huniq i p_k hi hp_k (by rw [hri, hrank_k])
    exact ⟨i, hi, hne_i, by omega, hcount.symm⟩
  · have hjk : j = p_k := huniq j p_k hj hp_k (by rw [hrj, hslot, hrank_k])
    exact ⟨i, hi, hne_i, by omega, hcount.symm⟩

/-- **The prune-level no-entry (right side):** a nonempty entry strictly right
    of the rank-`k` pre-position survives the prune strictly right of the
    k-slot. -/
lemma kSlot_lt_count_of_right [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k)
    {pE : ℕ} (hpE : pE < ps.length) (hneE : (ps.get ⟨pE, hpE⟩).s.Nonempty)
    (hgt : p_k < pE) :
    kSlot < ((ps.take pE).filter (·.s.Nonempty)).length := by
  obtain ⟨i, hi, hne_i, hile, hcount⟩ :=
    kSlot_source_le ps hpw p_k hp_k hrank_k huniq kSlot hq hslot
  have hlt := filter_nonempty_position_lt ps i pE hi hpE (by omega) hne_i
  omega

/-- **The k-slot is at least the prune-position of any nonempty entry left of
    the rank-`k` pre-position:** no nonempty entry between the k-emission's
    source and `p_k` exists, and the emission's source is nonempty. -/
lemma count_le_kSlot_of_nonempty_lt [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k)
    {g : ℕ} (hg : g < ps.length) (hne_g : (ps.get ⟨g, hg⟩).s.Nonempty)
    (hgp : g < p_k) :
    ((ps.take g).filter (·.s.Nonempty)).length ≤ kSlot := by
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := slice_source_count ps kSlot hq
  have hspan := slice_rank_source_span ps hpw i hi hne_i kSlot hq hcount hsets.symm
  have hgi : g ≤ i := by
    by_contra hcon
    push Not at hcon
    rcases hspan with h | ⟨j, hj, hij, hemp, hrj, hbetween⟩
    · have hik : (ps.get ⟨i, hi⟩).r = k := by rw [← h, hslot]
      have : i = p_k := huniq i p_k hi hp_k (hik.trans hrank_k.symm)
      omega
    · have hjk : j = p_k := huniq j p_k hj hp_k (hrj.trans (hslot.trans hrank_k.symm))
      exact hbetween g hg hcon (by omega) hne_g
  rcases lt_or_eq_of_le hgi with hlt | heq
  · have hlt' := filter_nonempty_position_lt ps g i hg hi hlt hne_g
    rw [hcount] at hlt'
    exact le_of_lt hlt'
  · rw [heq, hcount]

/-- **The merged rank of a rank-`k` member's group is `k`** (for a threshold
    `≥ k`): no group member has a smaller rank (C1 singletons). -/
lemma mergedEntry_rank_eq_of_member {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {v : ℕ} (hvK : v ≤ K) (l : Fin ps.length) (hl : (ps[l]'l.isLt).r = v) :
    (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).r = v := by
  refine le_antisymm (Nat.sInf_le ⟨l, rfl, hl⟩) ?_
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, hi, hr⟩ := mergedEntry_rank_mem σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩
  have hsingle := σ.lt_k_single i (by rw [← hr]; exact lt_of_lt_of_le hcon hvK) l hi.symm
  have heq : (ps[i]'i.isLt).r = v := by
    have hfi : (⟨i, i.isLt⟩ : Fin ps.length) = ⟨l, l.isLt⟩ := Fin.ext hsingle.symm
    have he : ps.get ⟨i, i.isLt⟩ = ps.get ⟨l, l.isLt⟩ :=
      congrArg (fun f => ps.get f) hfi
    change (ps.get ⟨i, i.isLt⟩).r = v
    rw [he]
    exact hl
  omega

/-- The merged ranks are nodup (distinct pruned ranks). -/
lemma mergeSlice_ranks_nodup {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    (h_dist : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    ((mergeSlice ps σ).map (·.r)).Nodup := by
  rw [mergeSlice_eq, List.map_ofFn, List.nodup_iff_pairwise_ne, List.pairwise_ofFn]
  intro i j hij hcon
  exact mergedEntry_rank_ne_of_ne σ h_dist i j (by omega) hcon

/-- **The count of merged ranks below `k` equals `k`** when every value below
    `k` occurs in the (distinct-rank) pre-slice and the threshold is `≥ k`. -/
lemma merged_lt_k_count_eq {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {k : ℕ} (hK : k ≤ K)
    (h_dist : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (h_all : ∀ v, v < k → ∃ (l : ℕ) (hl : l < ps.length), (ps[l]'hl).r = v) :
    ((mergeSlice ps σ).filter (·.r < k)).length = k := by
  have hnod := mergeSlice_ranks_nodup σ h_dist
  have hnodf : (((mergeSlice ps σ).filter (·.r < k)).map (·.r)).Nodup :=
    hnod.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      (List.filter_sublist (p := fun x : PreEntry Q => decide (x.r < k))
        (l := mergeSlice ps σ)))
  have hmapval : ∀ x ∈ ((mergeSlice ps σ).filter (·.r < k)).map (·.r), x < k := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_filter] at he
    exact decide_eq_true_iff.mp he.2
  refine le_antisymm ?_ ?_
  · -- upper: distinct values strictly below `k`
    have hcard : (((mergeSlice ps σ).filter (·.r < k)).map (·.r)).toFinset.card ≤ k := by
      have hsub : (((mergeSlice ps σ).filter (·.r < k)).map (·.r)).toFinset
          ⊆ Finset.range k := by
        intro x hx
        rw [Finset.mem_range]
        exact hmapval x (List.mem_toFinset.mp hx)
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_range] at h1
    rw [List.toFinset_card_of_nodup hnodf, List.length_map] at hcard
    exact hcard
  · -- lower: every value below `k` occurs as a merged rank
    have hsub : Finset.range k ⊆ (((mergeSlice ps σ).filter (·.r < k)).map (·.r)).toFinset := by
      intro v hv
      rw [Finset.mem_range] at hv
      obtain ⟨l, hl, hlr⟩ := h_all v hv
      -- the group of `l` has merged rank `v`
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨mergedEntry ps σ
        ⟨σ.grp ⟨l, hl⟩, mergeSlotOf_lt_grpMax σ ⟨l, hl⟩⟩, ?_, ?_⟩)
      · rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mergeSlice_eq]
          exact List.mem_ofFn.mpr ⟨⟨σ.grp ⟨l, hl⟩, mergeSlotOf_lt_grpMax σ ⟨l, hl⟩⟩, rfl⟩
        · rw [decide_eq_true_iff, mergedEntry_rank_eq_of_member σ (by omega : v ≤ K) ⟨l, hl⟩ hlr]
          exact hv
      · exact mergedEntry_rank_eq_of_member σ (by omega : v ≤ K) ⟨l, hl⟩ hlr
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hnodf, List.length_map] at h1
    exact h1

/-- **Every value below `k` occurs in the pruned step-slice** (the frozen
    zone): the count is exactly `k`, and the distinct surviving ranks below
    `k` must then be all of `{0, …, k-1}`. -/
lemma frozen_all_below [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ i : ℕ}
    (R : Regime nba hne htotal w k i₀) (hi : i₀ ≤ i) {v : ℕ} (hv : v < k) :
    ∃ (l : ℕ) (hl : l < (prune (step nba ((pipeSeq nba hne htotal w i).comp)
        (w i))).slice.length),
      ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.get
        ⟨l, hl⟩).r = v := by
  have hi1 : 1 ≤ i := le_trans R.hi₀ hi
  set sl : PreSlice Q := (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
    with hsl
  have hnod : (sl.map (·.r)).Nodup := by
    rw [hsl]
    exact prune_ranks_nodup _ (step_ranks_nodup_gen nba _ (w i))
  have hnodf : ((sl.filter (·.r < k)).map (·.r)).Nodup :=
    hnod.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      (List.filter_sublist (p := fun x : PreEntry Q => decide (x.r < k)) (l := sl)))
  have hfloor : k ≤ (sl.filter (·.r < k)).length := by
    have hdom : k ≤ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank :=
      le_domRank_of_not_active_below _
        (R.hno_small i hi) (by have := R.hk_card; omega)
    have har : k ≤ (macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
        w (htrans_of_total nba htotal w) i).comp.arity := by
      have h := R.hlt i hi
      change k < (macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
        w (htrans_of_total nba htotal w) i).comp.arity at h
      omega
    have hthis := frozen_of_arity_geσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
      w (htrans_of_total nba htotal w) k i hi1 hdom har
    rw [show (prune (step nba (macroStateSeqσ nba (identityMergeStrategy Q)
        (initialMacroState nba hne) w (htrans_of_total nba htotal w) i).comp
        (w i))).slice = sl from by rw [hsl]; rfl] at hthis
    exact hthis
  have hcap : (sl.filter (·.r < k)).length ≤ k := by
    have hcard : ((sl.filter (·.r < k)).map (·.r)).toFinset.card ≤ k := by
      have hsub : ((sl.filter (·.r < k)).map (·.r)).toFinset ⊆ Finset.range k := by
        intro x hx
        rw [Finset.mem_range]
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        rw [List.mem_filter] at he
        exact decide_eq_true_iff.mp he.2
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_range] at h1
    rw [List.toFinset_card_of_nodup hnodf, List.length_map] at hcard
    exact hcard
  have hlen : (sl.filter (·.r < k)).length = k := le_antisymm hcap hfloor
  have hrange : Finset.range k ⊆ ((sl.filter (·.r < k)).map (·.r)).toFinset := by
    intro x hx
    by_contra hcon
    have hsub : ((sl.filter (·.r < k)).map (·.r)).toFinset ⊆ (Finset.range k).erase x := by
      intro y hy
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hyx
        exact hcon (hyx ▸ hy)
      · rw [Finset.mem_range]
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        rw [List.mem_filter] at he
        exact decide_eq_true_iff.mp he.2
    have hcard2 : ((sl.filter (·.r < k)).map (·.r)).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup hnodf, List.length_map, hlen]
    have h1 := Finset.card_le_card hsub
    rw [hcard2, Finset.card_erase_of_mem hx, Finset.card_range] at h1
    omega
  have hvmem : v ∈ ((sl.filter (·.r < k)).map (·.r)).toFinset :=
    hrange (Finset.mem_range.mpr hv)
  obtain ⟨e, he, her⟩ := List.mem_map.mp (List.mem_toFinset.mp hvmem)
  rw [List.mem_filter] at he
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he.1
  refine ⟨l, ?_, ?_⟩
  · rw [hsl]
    exact hl
  · change (sl.get ⟨l, hl⟩).r = v
    rw [List.get_eq_getElem, hle]
    exact her

/-- A member's state lies in its merged group's set. -/
lemma mem_mergedEntry_of_mem {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    {l : Fin ps.length} {q : Q} (hq : q ∈ (ps[l]'l.isLt).s) :
    q ∈ (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).s := by
  show q ∈ ⋃ i : Fin ps.length, if σ.grp i = (σ.grp l) then (ps[i]'i.isLt).s else ∅
  rw [Set.mem_iUnion]
  exact ⟨l, by rw [if_pos rfl]; exact hq⟩

/-! ## The transition spec and the next-component connections

A named spec for the identity transition's merge (the `σ.choose` argument of
`msComponentTransition`/`transSliceM`), plus the two rfl-connections between
a component's projections and the transition slice.  This avoids the
internal-argument plumbing entirely. -/

/-- The merge spec of the identity transition at `(c, x)`. -/
noncomputable def pipeSpec [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank :=
  (identityMergeStrategy Q).choose (prune (step nba c x)).slice
    (prune (step nba c x)).domRank (prune (step nba c x)).green
    (by have hlen := normalize_length (prune (step nba c x)).slice; omega)

/-- The transition slice of the identity transition (the `transSliceM` mirror
    of `msComponentTransition`'s slice). -/
lemma transSliceM_eq_mergeSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    transSliceM nba c x (identityMergeStrategy Q) hpos
      = normalize (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos)) := rfl

/-- The arity of the next component is the merged slice's length. -/
lemma msComponentTransition_arity_eq [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity
      = (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos)).length := by
  unfold msComponentTransition preSliceToComponent_normalize preSliceToComponent
  change (normalize (mergeSlice (prune (step nba c x)).slice _)).length
    = (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos)).length
  rw [normalize_length, mergeSlice_length, mergeSlice_length]
  rfl

/-- **A merged group's state lies in the next component's set** — the
    membership half of the component connection. -/
lemma nextComp_sets_mem [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (j : Fin ((pipeSpec nba c x hpos).grpMax + 1))
    (hj : (j : ℕ) < (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity)
    {q : Q}
    (hq : q ∈ (mergedEntry (prune (step nba c x)).slice (pipeSpec nba c x hpos) j).s) :
    q ∈ (msComponentTransition nba c x (identityMergeStrategy Q) hpos).sets ⟨j, hj⟩ := by
  have hj' : (j : ℕ)
      < (normalize (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos))).length := by
    rw [normalize_length, ← msComponentTransition_arity_eq nba c x hpos]
    exact hj
  have h1 : q ∈ ((normalize (mergeSlice (prune (step nba c x)).slice
      (pipeSpec nba c x hpos))).get ⟨(j : ℕ), hj'⟩).s := by
    simp only [normalize]
    rw [List.get_eq_getElem, List.getElem_mapIdx, mergeSlice_getElem]
    exact hq
  exact h1

/-- **The next component's rank is the merged rank** — the rank half of the
    component connection. -/
lemma nextComp_rank_eq [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (j : Fin ((pipeSpec nba c x hpos).grpMax + 1))
    (hj : (j : ℕ) < (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity) :
    (((msComponentTransition nba c x (identityMergeStrategy Q) hpos).rank ⟨j, hj⟩ : Fin _) : ℕ)
      = ((normalize (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos))).get
          ⟨(j : ℕ), by
            rw [normalize_length, ← msComponentTransition_arity_eq nba c x hpos]
            exact hj⟩).r := rfl

/-- **A successor's target position is the merged group of its step-position's
    survivor** (the identity transition): any step pre-entry position carrying
    `q` determines the level-`(t+1)` position of `q`. -/
lemma target_pos_eq_grp_count [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {t : ℕ}
    {pE : ℕ} (hpE : pE < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length)
    {q : Q} (hqE : q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[pE]'hpE).s)
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    ∃ (u : ℕ) (hu : u < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      u = (((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).take pE).filter
            (fun e : PreEntry Q => e.s.Nonempty)).length
      ∧ (j' : ℕ) = ((pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t)
            (htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t)))).grp ⟨u, hu⟩ : ℕ) := by
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  obtain ⟨u, hu, huset, hucount⟩ :=
    prune_slice_getElem_of_nonempty (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
      pE hpE ⟨q, hqE⟩
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hqmem : q ∈ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨u, hu⟩).s := by
    rw [List.get_eq_getElem, huset]
    exact hqE
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩).s :=
    mem_mergedEntry_of_mem sp hqmem
  have hgE_lt : (sp.grp ⟨u, hu⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨u, hu⟩)
  have hq_comp : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    nextComp_sets_mem nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩ hgE_lt hq_merged
  have hj'_eq : j' = (⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ :
      Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      (((pipeSeq nba hne htotal w (t + 1)).comp).disjoint j' _ hne') hqj') hq_comp
  exact ⟨u, hu, hucount, by rw [hj'_eq]⟩

/-- **The next level's rank-`k` position is the k-slot's merged group**: the
    dense normalized rank of the k-group is `k` (the frozen count), and ranks
    are injective. -/
lemma rankIdx_succ_eq_grp_kSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t) :
    ((rankIdx nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) : Fin _) : ℕ)
      = ((pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t)
            (htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t)))).grp
          (kSlot nba hne htotal w (le_trans R.hi₀ ht) (R.hlt t ht) (R.hk_nred t ht)) : ℕ) := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  set kS : Fin ((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).length :=
    kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) with hkS
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get kS).r = k :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hk_le : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get ⟨l, hl⟩).r = v :=
    fun v hv => frozen_all_below nba hne htotal w R ht hv
  have hgk_rank : (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp kS, mergeSlotOf_lt_grpMax sp kS⟩).r = k :=
    mergedEntry_rank_eq_of_member sp hk_le kS hslot
  have hcount_eq : ((mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).filter
        (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq sp hk_le hdist h_all
  have h_inj : ∀ (a b : ℕ) (ha : a < (mergeSlice
        (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length)
      (hb : b < (mergeSlice
        (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length),
      a ≠ b →
      (((mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice
        sp))[a]'ha).r
        ≠ (((mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice
        sp))[b]'hb).r := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (List.nodup_iff_pairwise_ne.mp (mergeSlice_ranks_nodup sp hdist))
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have := hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt
      rwa [List.getElem_map, List.getElem_map] at this
    · have := hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt
      rw [List.getElem_map, List.getElem_map] at this
      exact fun hc => this hc.symm
  have hgK_lt : (sp.grp kS)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax kS)
  have hcomp_rankM : (((msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
      (identityMergeStrategy Q) hposN).rank
      ⟨sp.grp kS, hgK_lt⟩ : Fin _) : ℕ) = k := by
    refine (nextComp_rank_eq nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp kS, mergeSlotOf_lt_grpMax sp kS⟩ hgK_lt).trans ?_
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp kS) (by
          rw [mergeSlice_length]
          exact Nat.lt_succ_of_le (sp.grp_le_grpMax kS))]
    rw [mergeSlice_getElem (j := ⟨sp.grp kS, mergeSlotOf_lt_grpMax sp kS⟩) (hj := _)]
    rw [hgk_rank]
    exact hcount_eq
  have hcomp_rank : (((pipeSeq nba hne htotal w (t + 1)).comp.rank
      (⟨sp.grp kS, hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)) : ℕ) = k :=
    hcomp_rankM
  have hri_eq : (rankIdx nba hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) : Fin _)
      = (⟨sp.grp kS, hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    (((pipeSeq nba hne htotal w (t + 1)).comp).rank_injective
      (Fin.ext ((rankIdx_spec nba hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega))).trans hcomp_rank.symm)))
  exact congrArg Fin.val hri_eq

/-- **The core of the right-side no-entry:** a state in a pre-entry strictly
    right of the rank-`k` child, surviving strictly right of the k-slot,
    reaches a next-level position strictly right of the rank-`k` set.  The
    argument: its group is strictly right of the k-group (C2 / C1), the
    k-group is the rank-`k` set at the next level, and target sets are
    disjoint. -/
lemma right_core [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {pE : ℕ} (hpE : pE < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length)
    {q : Q} (hqE : q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[pE]'hpE).s)
    (hlt_count : (kSlot nba hne htotal w (le_trans R.hi₀ ht) (R.hlt t ht)
        (R.hk_nred t ht) : Fin _)
      < (((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).take pE).filter
          (fun e : PreEntry Q => e.s.Nonempty)).length)
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    (rankIdx nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) : Fin _) < j' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  -- the surviving member at the take-count of `pE`
  obtain ⟨u, hu, huset, hucount⟩ :=
    prune_slice_getElem_of_nonempty (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
      pE hpE ⟨q, hqE⟩
  have hkSl_lt : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length :=
    (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hklt_u : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _) < u :=
    hucount ▸ hlt_count
  -- the transition spec
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hk_le : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  have hgrp := MergeSpec.grp_lt_of_right sp hk_le
    (p := ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) hslot
    ⟨u, hu⟩ hklt_u
  -- q lies in the merged group of `u`
  have hqmem : q ∈ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨u, hu⟩).s := by
    rw [List.get_eq_getElem, huset]
    exact hqE
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩).s :=
    mem_mergedEntry_of_mem sp hqmem
  -- the next component's connections (via `pipeSeq_comp_succ`, defeq)
  have hgE_lt : (sp.grp ⟨u, hu⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨u, hu⟩)
  have hq_compM : q ∈ (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
      (identityMergeStrategy Q) hposN).sets ⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ :=
    nextComp_sets_mem nba _ (w t) hposN ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩
      hgE_lt hq_merged
  have hq_comp : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    hq_compM
  have hj'_eq : j' = ⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      (((pipeSeq nba hne htotal w (t + 1)).comp).disjoint j' _ hne') hqj') hq_comp
  -- the rank-`k` position at the next level is the k-group
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get ⟨l, hl⟩).r
        = v :=
    fun v hv => frozen_all_below nba hne htotal w R ht hv
  have hgk_rank : (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩⟩).r = k :=
    mergedEntry_rank_eq_of_member sp hk_le _ hslot
  have hcount_eq : ((mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).filter
        (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq sp hk_le hdist h_all
  have h_inj : ∀ (a b : ℕ) (ha : a < (mergeSlice
        (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length)
      (hb : b < (mergeSlice
        (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length),
      a ≠ b →
      (((mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice
        sp))[a]'ha).r
        ≠ (((mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice
        sp))[b]'hb).r := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (List.nodup_iff_pairwise_ne.mp (mergeSlice_ranks_nodup sp hdist))
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have := hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt
      rwa [List.getElem_map, List.getElem_map] at this
    · have := hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt
      rw [List.getElem_map, List.getElem_map] at this
      exact fun hc => this hc.symm
  have hgK_lt : (sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax _)
  have hcomp_rankM : (((msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
      (identityMergeStrategy Q) hposN).rank
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin _) : ℕ) = k := by
    refine (nextComp_rank_eq nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩⟩ hgK_lt).trans ?_
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) (by
          rw [mergeSlice_length]
          exact Nat.lt_succ_of_le (sp.grp_le_grpMax _))]
    rw [mergeSlice_getElem
      (j := ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩⟩) (hj := _)]
    rw [hgk_rank]
    exact hcount_eq
  have hcomp_rank : (((pipeSeq nba hne htotal w (t + 1)).comp.rank
      (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)) : ℕ) = k :=
    hcomp_rankM
  have hri_eq : (rankIdx nba hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) : Fin _)
      = (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
          hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    (((pipeSeq nba hne htotal w (t + 1)).comp).rank_injective
      (Fin.ext ((rankIdx_spec nba hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega))).trans hcomp_rank.symm)))
  rw [hri_eq, hj'_eq]
  exact Fin.lt_def.mpr (by simpa only [Fin.val_mk] using hgrp)

/-- **Right side no-entry** (thesis det:1895–1898): a state reached from a
    node strictly right of the rank-`k` set lands strictly right of the
    rank-`k` set at the next level. -/
theorem right_no_entry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj : (rankIdx nba hne htotal w k t (le_trans R.hi₀ ht) (R.hlt t ht) : Fin _) < j)
    {q : Q} (hq : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t))
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    (rankIdx nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) : Fin _) < j' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  -- the rank-k child position
  have hp_k : 2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
    rw [step_length]
    have := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  have hrank_k : ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[
      2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1]'hp_k).r = k := by
    rw [step_entry_rightChild nba _ (w t) _ hp_k]
    exact rankIdx_spec nba hne htotal w k t hi1 (R.hlt t ht)
  have huniq : ∀ (a b : ℕ)
      (ha : a < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length)
      (hb : b < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
      ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[a]'ha).r
        = ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[b]'hb).r → a = b := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (show ((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).map (·.r)).Pairwise (· ≠ ·)
        from step_ranks_nodup_gen nba _ (w t))
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt (by
          rw [List.getElem_map, List.getElem_map]; exact hab)
    · exact hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt (by
          rw [List.getElem_map, List.getElem_map]; exact hab.symm)
  have hkSl_lt : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length :=
    (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hq' : q ∈ leftChild nba ((pipeSeq nba hne htotal w t).comp) j (w t)
      ∨ q ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t) := by
    have hqq := hq
    rw [reducedSucc_eq_leftChild_union_rightChild] at hqq
    exact hqq
  have hgtL : 2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < 2 * (j : ℕ) := by
    have := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    have := j.isLt
    have := hj
    omega
  have hgtR : 2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < 2 * (j : ℕ) + 1 := by
    have := j.isLt
    have := hj
    omega
  -- the child entry's pre-position and its state
  have hchild : (∃ (hpE : 2 * (j : ℕ)
        < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
      q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * (j : ℕ)]'hpE).s)
    ∨ (∃ (hpE : 2 * (j : ℕ) + 1
        < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
      q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * (j : ℕ) + 1]'hpE).s) := by
    rcases hq' with hL | hR
    · have hpE : 2 * (j : ℕ)
          < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
        rw [step_length]; have := j.isLt; omega
      refine Or.inl ⟨hpE, ?_⟩
      rw [step_entry_leftChild nba _ (w t) j hpE]; exact hL
    · have hpE : 2 * (j : ℕ) + 1
          < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
        rw [step_length]; have := j.isLt; omega
      refine Or.inr ⟨hpE, ?_⟩
      rw [step_entry_rightChild nba _ (w t) j hpE]; exact hR
  rcases hchild with ⟨hpE, hqE⟩ | ⟨hpE, hqE⟩
  · exact right_core nba hne htotal w R ht hpE hqE
      (kSlot_lt_count_of_right (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
        (step_pairwise_disjoint nba _ (w t))
        (2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1) hp_k hrank_k
        huniq (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hkSl_lt hslot
        hpE ⟨q, hqE⟩ hgtL)
      j' hqj'
  · exact right_core nba hne htotal w R ht hpE hqE
      (kSlot_lt_count_of_right (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
        (step_pairwise_disjoint nba _ (w t))
        (2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1) hp_k hrank_k
        huniq (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hkSl_lt hslot
        hpE ⟨q, hqE⟩ hgtR)
      j' hqj'

/-- The number of merged ranks below `d` is at most `d` (distinct values in
    `{0, …, d-1}`). -/
lemma merged_rank_below_count_le {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {d : ℕ}
    (h_dist : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    ((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).length ≤ d := by
  have hnod := mergeSlice_ranks_nodup σ h_dist
  have hnodf : (((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).map (·.r)).Nodup :=
    hnod.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      (List.filter_sublist (p := fun x : PreEntry Q => decide (x.r < d)) (l := _)))
  have hcard : (((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).map
      (·.r)).toFinset.card ≤ d := by
    have hsub : (((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).map
        (·.r)).toFinset ⊆ Finset.range d := by
      intro x hx
      rw [Finset.mem_range]
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      rw [List.mem_filter] at he
      exact decide_eq_true_iff.mp he.2
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_range] at h1
  rw [List.toFinset_card_of_nodup hnodf, List.length_map] at hcard
  exact hcard

/-- **The lineage step** (thesis det:1878–1885): a set with dense rank below
    `k` always has a non-accepting reduced successor whose lineage keeps a
    dense rank below `k` — the rank can never go red or green, so the set
    lies on a bad path. -/
lemma bad_step [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj : ((pipeSeq nba hne htotal w t).comp.rank j : ℕ) < k) :
    ∃ j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity,
      ((pipeSeq nba hne htotal w (t + 1)).comp.rank j' : ℕ) < k
      ∧ dagEdge nba hne htotal w t j j'
      ∧ ¬ dagMarked nba hne htotal w t j j' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have hdom : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  -- the right child's surviving entry, with its exact rank
  obtain ⟨idx, hidx, hset, hrank⟩ :=
    rc_survives_position_exact nba ((pipeSeq nba hne htotal w t).comp) (w t) k j hdom hj
  -- a non-accepting successor
  have hne_rc : (rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t)).Nonempty := by
    have hmem_rc : (⟨rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t),
        (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)⟩ : PreEntry Q)
        ∈ step nba ((pipeSeq nba hne htotal w t).comp) (w t) :=
      rightChild_rank_is_original nba _ j (w t)
    exact nonempty_of_rank_lt_domRank _ _
      hmem_rc (by simpa only [Fin.val_eq_val] using lt_of_lt_of_le hj hdom)
  obtain ⟨q, hqR⟩ := hne_rc
  have hqΔ : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t) := hqR.1
  have hqF : q ∉ nba.accept := hqR.2
  -- the target position: the merged group of `idx`, normalized
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hk_le : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank := hdom
  have hidx_m : idx < ((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).length :=
    hidx
  have hqmem : q ∈ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨idx, hidx⟩).s := by
    rw [hset]
    exact ⟨hqR.1, hqR.2⟩
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩).s :=
    mem_mergedEntry_of_mem sp hqmem
  have hgrp_rank : (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩).r
      = (((pipeSeq nba hne htotal w t).comp).rank j : ℕ) :=
    mergedEntry_rank_eq_of_member sp (by omega : (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)
      ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank) ⟨idx, hidx⟩ hrank
  have hgrp_lt : (sp.grp ⟨idx, hidx⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨idx, hidx⟩)
  have hqj'' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    nextComp_sets_mem nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩ hgrp_lt hq_merged
  refine ⟨(⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity),
    ?_, ?_, ?_⟩
  · -- the target's dense rank stays below `k`
    have hcomp_rank : (((pipeSeq nba hne htotal w (t + 1)).comp.rank
        (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)) : ℕ)
        = ((normalize (mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp)
            (w t))).slice sp)).get
            ⟨sp.grp ⟨idx, hidx⟩, by
              rw [normalize_length, mergeSlice_length]
              exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨idx, hidx⟩)⟩).r :=
      nextComp_rank_eq nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
        ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩ hgrp_lt
    rw [hcomp_rank]
    have h_inj : ∀ (a b : ℕ) (ha : a < (mergeSlice
          (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length)
        (hb : b < (mergeSlice
          (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length),
        a ≠ b →
        (((mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice
          sp))[a]'ha).r
          ≠ (((mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice
          sp))[b]'hb).r := by
      intro a b ha hb hab
      have hpair := List.pairwise_iff_getElem.mp
        (List.nodup_iff_pairwise_ne.mp (mergeSlice_ranks_nodup sp hdist))
      rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
      · have := hpair a b (by rw [List.length_map]; exact ha)
          (by rw [List.length_map]; exact hb) hlt
        rwa [List.getElem_map, List.getElem_map] at this
      · have := hpair b a (by rw [List.length_map]; exact hb)
          (by rw [List.length_map]; exact ha) hgt
        rw [List.getElem_map, List.getElem_map] at this
        exact fun hc => this hc.symm
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp ⟨idx, hidx⟩) (by
        rw [mergeSlice_length]
        exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨idx, hidx⟩))]
    rw [mergeSlice_getElem (j := ⟨sp.grp ⟨idx, hidx⟩,
      mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩) (hj := _)]
    rw [hgrp_rank]
    have := merged_rank_below_count_le sp hdist
      (d := (((pipeSeq nba hne htotal w t).comp).rank j : ℕ))
    omega
  · -- the edge exists
    refine ⟨q, ?_⟩
    show q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t)
      ∩ (pipeSeq nba hne htotal w (t + 1)).comp.sets
          (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    exact ⟨hqΔ, hqj''⟩
  · -- the edge is unmarked
    intro hmarked
    exact hqF (hmarked (by
      show q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t)
        ∩ (pipeSeq nba hne htotal w (t + 1)).comp.sets
            (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
      exact ⟨hqΔ, hqj''⟩))

/-- Reachability along unmarked run-DAG edges with dense ranks below `k`
    (the bad path's prefixes). -/
inductive BadReach [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k t j₀ : ℕ) : ℕ → ℕ → Prop
  | zero (hb : j₀ < (pipeSeq nba hne htotal w t).comp.arity)
      (hr : ((pipeSeq nba hne htotal w t).comp.rank ⟨j₀, hb⟩ : ℕ) < k) :
      BadReach nba hne htotal w k t j₀ 0 j₀
  | step {s j j'} (h : BadReach nba hne htotal w k t j₀ s j)
      (hb : j < (pipeSeq nba hne htotal w (t + s)).comp.arity)
      (hr : ((pipeSeq nba hne htotal w (t + s)).comp.rank ⟨j, hb⟩ : ℕ) < k)
      (hb' : j' < (pipeSeq nba hne htotal w (t + (s + 1))).comp.arity)
      (hr' : ((pipeSeq nba hne htotal w (t + (s + 1))).comp.rank ⟨j', hb'⟩ : ℕ) < k)
      (hedge : dagEdge nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩)
      (hnm : ¬ dagMarked nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩) :
      BadReach nba hne htotal w k t j₀ (s + 1) j'

/-- The bad-path relation between consecutive reachable positions. -/
def BadRel [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (t : ℕ) (s j j' : ℕ) : Prop :=
  ∃ (hb : j < (pipeSeq nba hne htotal w (t + s)).comp.arity)
    (hb' : j' < (pipeSeq nba hne htotal w (t + (s + 1))).comp.arity),
    dagEdge nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩
    ∧ ¬ dagMarked nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩

lemma BadReach.eq_of_zero [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k t j₀ j : ℕ}
    (h : BadReach nba hne htotal w k t j₀ 0 j) :
    j = j₀ := by
  cases h with
  | zero hb hr => rfl

lemma BadReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k t j₀ : ℕ} {s j : ℕ}
    (h : BadReach nba hne htotal w k t j₀ s j) :
    j < (pipeSeq nba hne htotal w (t + s)).comp.arity := by
  induction h with
  | zero hb hr => exact hb
  | step h hb hr hb' hr' hedge hnm ih => exact hb'

lemma BadReach.rank_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k t j₀ : ℕ} {s j : ℕ}
    (h : BadReach nba hne htotal w k t j₀ s j) :
    ((pipeSeq nba hne htotal w (t + s)).comp.rank ⟨j, h.bound nba hne htotal w⟩ : ℕ) < k := by
  induction h with
  | zero hb hr => exact hr
  | step h hb hr hb' hr' hedge hnm ih => exact hr'

/-- One unmarked extension of a reachable prefix. -/
lemma badReach_steps [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {j₀ : ℕ} {s j : ℕ} (h : BadReach nba hne htotal w k t j₀ s j) :
    ∃ j', BadReach nba hne htotal w k t j₀ (s + 1) j'
      ∧ BadRel nba hne htotal w t s j j' := by
  have hb := h.bound nba hne htotal w
  have hr := h.rank_lt nba hne htotal w
  obtain ⟨j', hr', hedge, hnm⟩ :=
    bad_step nba hne htotal w R (by omega : i₀ ≤ t + s) ⟨j, hb⟩ hr
  exact ⟨j'.1,
    .step h hb hr j'.2 hr' hedge hnm,
    ⟨hb, j'.2, hedge, hnm⟩⟩

/-- **The boundary set lies on a bad path** (thesis det:1880–1885): a set
    with dense rank below `k` starts an infinite unmarked run-DAG path.  The
    path is extracted with König's lemma from the reachable-prefix sets. -/
lemma badFrom_of_rank_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j₀ : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj₀ : ((pipeSeq nba hne htotal w t).comp.rank j₀ : ℕ) < k) :
    BadFrom nba hne htotal w t j₀.1 := by
  have hS : ∀ s, ({(j : ℕ) | BadReach nba hne htotal w k t j₀.1 s j}).Nonempty := by
    intro s
    induction s with
    | zero => exact ⟨j₀.1, .zero j₀.2 hj₀⟩
    | succ s ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨j', hj', -⟩ := badReach_steps nba hne htotal w R ht hj
      exact ⟨j', hj'⟩
  have hSfin : ∀ s, ({(j : ℕ) | BadReach nba hne htotal w k t j₀.1 s j}).Finite := fun s =>
    Set.Finite.subset
      (Finset.finite_toSet
        (Finset.range ((pipeSeq nba hne htotal w (t + s)).comp.arity + 1)))
      (fun j hj => by
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.le_of_lt (hj.bound nba hne htotal w)))
  have hR : ∀ s j', j' ∈ {(j : ℕ) | BadReach nba hne htotal w k t j₀.1 (s + 1) j} →
      ∃ j ∈ {(j : ℕ) | BadReach nba hne htotal w k t j₀.1 s j},
        BadRel nba hne htotal w t s j j' := by
    intro s j' hj'
    cases hj' with
    | step h hb hr hb' hr' hedge hnm => exact ⟨_, h, hb, hb', hedge, hnm⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite _ (BadRel nba hne htotal w t) hS hSfin hR
  refine ⟨f, fun s => (hfS s).bound nba hne htotal w, ?_, ?_, ?_⟩
  · exact (hfS 0).eq_of_zero nba hne htotal w
  · intro s
    exact (hfR s).2.2.1
  · intro s
    exact (hfR s).2.2.2

/-- The left subtree boundary lies strictly left of the rank-`k` position. -/
lemma leftBound_lt_rankIdx [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    {j : Fin (pipeSeq nba hne htotal w i).comp.arity}
    (hj : (pipeSeq nba hne htotal w i).comp.leftBound
      (rankIdx nba hne htotal w k i hi hklt) = some j) :
    (j : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) := by
  unfold Component.leftBound at hj
  by_cases h : ∃ j' : Fin (pipeSeq nba hne htotal w i).comp.arity,
      (j' : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) ∧
      (pipeSeq nba hne htotal w i).comp.rank j' ≤
        (pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hklt) ∧
      ∀ k' : Fin (pipeSeq nba hne htotal w i).comp.arity,
        (j' : ℕ) < (k' : ℕ) → (k' : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) →
        (pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hklt) <
          (pipeSeq nba hne htotal w i).comp.rank k'
  · rw [dif_pos h] at hj
    rw [Option.some.injEq] at hj
    obtain hspec := h.choose_spec
    rw [show h.choose = j from hj] at hspec
    exact hspec.1
  · rw [dif_neg h] at hj
    simp at hj

/-- **The bad left neighbour is at least the left subtree boundary**
    (thesis det:1880–1885): the boundary set's rank is `< k`, so it starts a
    bad path, and `goodLeft` is the maximal such index. -/
lemma goodLeft_ge_leftBound [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ i : ℕ}
    (R : Regime nba hne htotal w k i₀) (hi : i₀ ≤ i) (hi1 : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    {lb : Fin (pipeSeq nba hne htotal w i).comp.arity}
    (hlb : (pipeSeq nba hne htotal w i).comp.leftBound
      (rankIdx nba hne htotal w k i hi1 hklt) = some lb) :
    ∃ l, goodLeft nba hne htotal w k i hi1 hklt = some l ∧ (lb : ℕ) ≤ l := by
  have hrank : ((pipeSeq nba hne htotal w i).comp.rank lb : ℕ) < k :=
    leftBound_rank_lt nba hne htotal w hi1 hklt hlb
  have hbad : BadFrom nba hne htotal w i lb.1 :=
    badFrom_of_rank_lt nba hne htotal w R hi lb hrank
  have hlbr : (lb : ℕ) < (rankIdx nba hne htotal w k i hi1 hklt : Fin _) :=
    leftBound_lt_rankIdx nba hne htotal w hi1 hklt hlb
  have hmem : (lb : ℕ) ∈ goodLeftCand nba hne htotal w k i hi1 hklt := by
    rw [goodLeftCand, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlbr, hbad⟩
  obtain ⟨l, hl⟩ : ∃ l, goodLeft nba hne htotal w k i hi1 hklt = some l := by
    cases hgl : goodLeft nba hne htotal w k i hi1 hklt with
    | none =>
      exact absurd hmem (by
        rw [goodLeft_none_iff nba hne htotal w k i hi1 hklt] at hgl
        rw [hgl]
        simp)
    | some l => exact ⟨l, rfl⟩
  exact ⟨l, hl, goodLeft_mem_bounds nba hne htotal w k i hi1 hklt hl hmem⟩

/-- A rank recorded at an empty position comes from an EMPTY entry. -/
lemma exists_empty_of_mem_ranksAtEmpty (ps : PreSlice Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty) :
    ∃ e ∈ ps, e.r = r ∧ ¬ e.s.Nonempty := by
  have key : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q), r ∈ (pruneWalk l held tr ac).ranksAtEmpty →
      r ∈ ac.ranksAtEmpty ∨ ∃ e ∈ l, e.r = r ∧ ¬ e.s.Nonempty := by
    intro l held tr ac
    induction l generalizing held tr ac with
    | nil =>
      simp only [pruneWalk]
      cases held with
      | none => intro h'; exact Or.inl h'
      | some e => intro h'; exact Or.inl h'
    | cons hd tl ih =>
      by_cases hhd : hd.s.Nonempty
      · simp only [pruneWalk, if_pos hhd]
        cases held with
        | none =>
          intro hr'
          rcases ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } hr' with
            hmem | ⟨e, hem, her, hne⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, her, hne⟩
        | some h =>
          intro hr'
          rcases ih (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                      imgAlphaHat := hd.r :: ac.imgAlphaHat } hr' with
            hmem | ⟨e, hem, her, hne⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, her, hne⟩
      · simp only [pruneWalk, if_neg hhd]
        intro hr'
        rcases ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                    imgAlphaHat := hd.r :: ac.imgAlphaHat } hr' with
          hmem | ⟨e, hem, her, hne⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Or.inr ⟨hd, List.mem_cons_self, rfl, hhd⟩
          · exact Or.inl hmem'
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, her, hne⟩
  rcases key ps none [] ⟨[], [], []⟩ hr with hmem | hex
  · simpa using hmem
  · exact hex

/-- **Green ranks are below the pool size** (a fresh left-child rank is never
    green): with the D6 *distinct* fresh ranks, the rank `poolSize + p` occurs
    only at position `2p`; a consolidation absorbing it would also absorb the
    adjacent right child (rank `< poolSize`), lowering the minimum. -/
lemma green_lt_poolSize [Fintype Q] (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) {r : ℕ}
    (hr : r ∈ (prune (step nba c x)).green) : r < poolSize := by
  by_contra hcon
  push Not at hcon
  -- step ranks are pairwise distinct
  have huniq : ∀ (a b : ℕ) (ha : a < (step nba c x).length) (hb : b < (step nba c x).length),
      ((step nba c x)[a]'ha).r = ((step nba c x)[b]'hb).r → a = b := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (show ((step nba c x).map (·.r)).Pairwise (· ≠ ·) from step_ranks_nodup_gen nba c x)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hpair a b (by rw [List.length_map]; exact ha) (by rw [List.length_map]; exact hb)
        hlt (by rw [List.getElem_map, List.getElem_map]; exact hab)
    · exact hpair b a (by rw [List.length_map]; exact hb) (by rw [List.length_map]; exact ha)
        hgt (by rw [List.getElem_map, List.getElem_map]; exact hab.symm)
  obtain ⟨hr_slice, hr_empty⟩ := (green_iff_in_slice_and_ranksAtEmpty (step nba c x) r).mp hr
  -- an EMPTY step entry of rank r
  obtain ⟨e₀, he₀, her₀, hne₀⟩ := exists_empty_of_mem_ranksAtEmpty (step nba c x) hr_empty
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he₀
  have hrj : ((step nba c x)[j]'hj).r = r := by rw [hje]; exact her₀
  have hne_j : ¬ ((step nba c x)[j]'hj).s.Nonempty := by rw [hje]; exact hne₀
  -- `r ≥ poolSize` forces the empty entry to be a left child with r = poolSize + p
  obtain ⟨p, hp_shape⟩ : ∃ p : Fin c.arity,
      ((step nba c x)[j]'hj) = (⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ : PreEntry Q) := by
    rcases step_entry_shape nba c x ((step nba c x)[j]'hj) (List.getElem_mem hj) with
      h | ⟨q, hq⟩
    · exact h
    · exfalso
      have hrq : ((step nba c x)[j]'hj).r = (c.rank q : ℕ) := by rw [hq]
      have := (c.rank q).isLt
      omega
  have hjp : j = 2 * (p : ℕ) := by
    have h2p : 2 * (p : ℕ) < (step nba c x).length := by
      rw [step_length]
      have := p.isLt
      omega
    have hentry := step_entry_leftChild nba c x p h2p
    exact huniq j (2 * (p : ℕ)) hj h2p (by rw [hp_shape, hentry])
  -- a pruned-slice entry of rank r and its nonempty source
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr_slice
  obtain ⟨u, hu, hue⟩ := List.mem_iff_getElem.mp he
  have hu_r : ((prune (step nba c x)).slice[u]'hu).r = r := by rw [hue]; exact her
  have hu_rg : ((prune (step nba c x)).slice.get ⟨u, hu⟩).r = r := by
    rw [List.get_eq_getElem]; exact hu_r
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := slice_source_count (step nba c x) u hu
  -- emission rank ≤ source rank
  have hem_le : ((prune (step nba c x)).slice[u]'hu).r ≤ ((step nba c x)[i]'hi).r := by
    obtain ⟨e', he', he's, he'r⟩ := nonempty_entry_survives_prune_rank_le (step nba c x)
      ((step nba c x).get ⟨i, hi⟩) (List.get_mem _ _) hne_i
    obtain ⟨u', hu', hue'⟩ := List.mem_iff_getElem.mp he'
    have hseteq : ((prune (step nba c x)).slice[u']'hu').s
        = ((prune (step nba c x)).slice[u]'hu).s := by
      rw [hue', he's]
      simpa only [List.get_eq_getElem] using hsets
    have huu' : u' = u :=
      prune_slice_set_injective (step nba c x) (step_pairwise_disjoint nba c x) u' u hu' hu hseteq
    have hfin : (⟨u', hu'⟩ : Fin (prune (step nba c x)).slice.length) = ⟨u, hu⟩ :=
      Fin.ext huu'
    have h1 : ((prune (step nba c x)).slice.get ⟨u, hu⟩).r = e'.r := by
      rw [← hfin]
      exact congrArg PreEntry.r hue'
    show ((prune (step nba c x)).slice.get ⟨u, hu⟩).r ≤ ((step nba c x)[i]'hi).r
    exact h1.symm ▸ he'r
  -- the span analysis
  have hspan := slice_rank_source_span (step nba c x) (step_pairwise_disjoint nba c x)
    i hi hne_i u hu hcount hsets.symm
  rcases hspan with h | ⟨j', hj', hij', hj'emp, hj'r, hbetween⟩
  · have hsrc : ((step nba c x)[i]'hi).r = r := by
      have h1 : ((prune (step nba c x)).slice.get ⟨u, hu⟩).r
          = ((step nba c x).get ⟨i, hi⟩).r := h
      rw [List.get_eq_getElem] at h1
      exact h1.symm.trans hu_r
    have hij : i = j := huniq i j hi hj (hsrc.trans hrj.symm)
    subst hij
    exact hne_j hne_i
  · have hj'j : j' = j := huniq j' j hj' hj ((hj'r.trans hu_rg).trans hrj.symm)
    have hsrc_ge : poolSize + (p : ℕ) ≤ ((step nba c x)[i]'hi).r := by
      have h1 := hem_le
      have h3 : poolSize + (p : ℕ) = r := by
        rw [hp_shape] at hrj
        exact hrj
      omega
    obtain ⟨q, hq_shape⟩ : ∃ q : Fin c.arity,
        ((step nba c x)[i]'hi) = (⟨leftChild nba c q x, poolSize + (q : ℕ)⟩ : PreEntry Q) := by
      rcases step_entry_shape nba c x ((step nba c x)[i]'hi) (List.getElem_mem hi) with
        h | ⟨q, hq⟩
      · exact h
      · exfalso
        have hrq : ((step nba c x)[i]'hi).r = (c.rank q : ℕ) := by rw [hq]
        have := (c.rank q).isLt
        omega
    have hq_ge : (p : ℕ) ≤ (q : ℕ) := by
      have h1 : ((step nba c x)[i]'hi).r = poolSize + (q : ℕ) := by rw [hq_shape]
      omega
    have hi2q : i = 2 * (q : ℕ) := by
      have h2q : 2 * (q : ℕ) < (step nba c x).length := by
        rw [step_length]
        have := q.isLt
        omega
      have hentry := step_entry_leftChild nba c x q h2q
      exact huniq i (2 * (q : ℕ)) hi h2q (by rw [hq_shape, hentry])
    omega


/-- **If the rank-`k` set's right child is nonempty, `k` is not green at
    this transition**: the label `k` sits at a nonempty position. -/
lemma k_not_green_of_rightChild_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol) {k : ℕ}
    (j : Fin c.arity) (hj : (c.rank j : ℕ) = k)
    {q : Q} (hq : q ∈ rightChild nba c j x) :
    k ∉ (prune (step nba c x)).green := by
  intro hgreen
  have hrae : k ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).ranksAtEmpty := by
    have := (green_iff_in_slice_and_ranksAtEmpty (step nba c x) k).mp hgreen
    exact this.2
  obtain ⟨e, he, her, hemp⟩ := exists_empty_of_mem_ranksAtEmpty (step nba c x) hrae
  have hmem_rc : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) ∈ step nba c x :=
    rightChild_rank_is_original nba c j x
  have hne_rc : (rightChild nba c j x).Nonempty := ⟨q, hq⟩
  have hrc_rank : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q).r = e.r := by
    rw [her, hj]
  -- the rank-k entry is unique, so `e` IS the nonempty right child
  have hpair := List.pairwise_iff_getElem.mp
    (show ((step nba c x).map (·.r)).Pairwise (· ≠ ·) from step_ranks_nodup_gen nba c x)
  obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp he
  obtain ⟨b, hb, hrb⟩ := List.mem_iff_getElem.mp hmem_rc
  have hab : a = b := by
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have hdis := hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt
      rw [List.getElem_map, List.getElem_map] at hdis
      exact hdis (by rw [hea, hrb, hrc_rank])
    · have hdis := hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt
      rw [List.getElem_map, List.getElem_map] at hdis
      exact hdis (by rw [hrb, hea, hrc_rank])
  have hee : e = (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) := by
    rw [← hea, ← hrb]
    subst hab
    rfl
  exact hemp (by rw [hee]; exact hne_rc)

/-- **The k-lineage step** (thesis det:1871–1875): an unmarked edge out of
    the rank-`k` set lands on the rank-`k` set at the next level and keeps
    `k` from being green. -/
lemma k_lineage_step [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj : ((pipeSeq nba hne htotal w t).comp.rank j : ℕ) = k)
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hedge : dagEdge nba hne htotal w t j j')
    (hnm : ¬ dagMarked nba hne htotal w t j j') :
    ((pipeSeq nba hne htotal w (t + 1)).comp.rank j' : ℕ) = k
    ∧ k ∉ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).green := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  obtain ⟨q, hqpiece, hqF⟩ :=
    exists_nacc_of_not_marked nba hne htotal w t j j' hedge hnm
  have hqΔ : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t) := hqpiece.1
  have hqR : q ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t) := ⟨hqΔ, hqF⟩
  have hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j' := hqpiece.2
  refine ⟨?_, k_not_green_of_rightChild_nonempty nba _ (w t) j hj hqR⟩
  -- the surviving rank-k entry is the k-slot; its set contains the right child
  have hmem_rc : (⟨rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t),
      (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)⟩ : PreEntry Q)
      ∈ step nba ((pipeSeq nba hne htotal w t).comp) (w t) :=
    rightChild_rank_is_original nba _ j (w t)
  obtain ⟨e', he', he's, he'r⟩ :=
    nonempty_entry_survives_prune_rank_le _ _ hmem_rc ⟨q, hqR⟩
  have he'r_eq : e'.r = k := by
    by_contra hne'
    have hfloor := consolidated_green_floor
      (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
      ⟨rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t),
        (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)⟩
      hmem_rc ⟨q, hqR⟩ (by
        intro e'' he'' hs''
        have hentry : e'' = (⟨rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t),
            (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)⟩ : PreEntry Q) := by
          by_contra hne''
          obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp he''
          obtain ⟨b, hb, hrb⟩ := List.mem_iff_getElem.mp hmem_rc
          have hab : a ≠ b := by
            intro hab'
            exact hne'' (by
              rw [← hea, ← hrb]
              subst hab'
              rfl)
          rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
          · have hd := List.pairwise_iff_get.mp
              (step_pairwise_disjoint nba ((pipeSeq nba hne htotal w t).comp) (w t))
              ⟨a, ha⟩ ⟨b, hb⟩ hlt
            rw [List.get_eq_getElem, List.get_eq_getElem] at hd
            rw [show (((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[a]'ha).s)
                = (((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[b]'hb).s)
                from by rw [hea, hrb, hs'']] at hd
            obtain ⟨z, hz⟩ := (show (((step nba ((pipeSeq nba hne htotal w t).comp)
              (w t))[b]'hb).s).Nonempty from by rw [hrb]; exact ⟨q, hqR⟩)
            exact (Set.disjoint_left.mp hd hz) hz
          · have hd := List.pairwise_iff_get.mp
              (step_pairwise_disjoint nba ((pipeSeq nba hne htotal w t).comp) (w t))
              ⟨b, hb⟩ ⟨a, ha⟩ hgt
            rw [List.get_eq_getElem, List.get_eq_getElem] at hd
            rw [show (((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[a]'ha).s)
                = (((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[b]'hb).s)
                from by rw [hea, hrb, hs'']] at hd
            obtain ⟨z, hz⟩ := (show (((step nba ((pipeSeq nba hne htotal w t).comp)
              (w t))[b]'hb).s).Nonempty from by rw [hrb]; exact ⟨q, hqR⟩)
            exact (Set.disjoint_left.mp hd hz) hz
        rw [hentry])
      e' he' he's (by rw [hj]; exact hne')
    have hdom : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
      le_domRank_of_not_active_below _
        (R.hno_small t ht) (by have := R.hk_card; omega)
    have hk_le_e : k ≤ e'.r := le_trans hdom hfloor
    have he'rk : e'.r ≤ k := by rw [← hj]; exact he'r
    exact hne' (le_antisymm he'rk hk_le_e)
  have hkSl_lt : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length :=
    (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hset_k : ∀ x, x ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t) →
      x ∈ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
        ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).s := by
    intro x hx
    have hentry : e' = (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
        ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) := by
      obtain ⟨p', hp', hpe'⟩ := List.mem_iff_getElem.mp he'
      rw [← hpe', List.get_eq_getElem]
      congr 1
      exact prune_step_pos_eq_of_rank_eq nba _ (w t) hp' hkSl_lt (by
        rw [hpe']
        exact he'r_eq.trans hslot.symm)
    rw [← hentry, he's]
    exact hx
  -- q is in the merged k-group
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hk_le : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩⟩).s :=
    mem_mergedEntry_of_mem sp (hset_k q hqR)
  have hgK_lt : (sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax _)
  have hq_comp : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    nextComp_sets_mem nba _ (w t) hposN
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩⟩
      hgK_lt hq_merged
  have hj'_eq : j' = (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
      hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      (((pipeSeq nba hne htotal w (t + 1)).comp).disjoint j' _ hne') hqj') hq_comp
  -- the target's rank is k (the counting argument)
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get ⟨l, hl⟩).r = v :=
    fun v hv => frozen_all_below nba hne htotal w R ht hv
  have hgk_rank : (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩⟩).r = k :=
    mergedEntry_rank_eq_of_member sp hk_le
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩ hslot
  have hcount_eq : ((mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).filter
        (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq sp hk_le hdist h_all
  have h_inj : ∀ (a b : ℕ) (ha : a < (mergeSlice
        (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length)
      (hb : b < (mergeSlice
        (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length),
      a ≠ b →
      (((mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice
        sp))[a]'ha).r
        ≠ (((mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice
        sp))[b]'hb).r := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (List.nodup_iff_pairwise_ne.mp (mergeSlice_ranks_nodup sp hdist))
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have := hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt
      rwa [List.getElem_map, List.getElem_map] at this
    · have := hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt
      rw [List.getElem_map, List.getElem_map] at this
      exact fun hc => this hc.symm
  have hcomp_rank : (((pipeSeq nba hne htotal w (t + 1)).comp.rank
      (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)) : ℕ) = k := by
    refine (nextComp_rank_eq nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩⟩
      hgK_lt).trans ?_
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) (by
        rw [mergeSlice_length]
        exact Nat.lt_succ_of_le (sp.grp_le_grpMax _))]
    rw [mergeSlice_getElem
      (j := ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩⟩)
      (hj := _), hgk_rank]
    exact hcount_eq
  rw [hj'_eq]
  exact hcomp_rank

/-- **The rank-`k` set never lies on a bad path** (thesis det:1871–1875): an
    unmarked path through it would stay on the k-lineage forever and keep `k`
    non-green — contradicting `∃ᶠ green`. -/
lemma not_badFrom_of_rank_eq_k [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj : ((pipeSeq nba hne htotal w t).comp.rank j : ℕ) = k) :
    ¬ BadFrom nba hne htotal w t j.1 := by
  rintro ⟨p, hp, hp0, hedge, hnm⟩
  have hrank : ∀ s, ((pipeSeq nba hne htotal w (t + s)).comp.rank ⟨p s, hp s⟩ : ℕ) = k := by
    intro s
    induction s with
    | zero => simpa only [hp0, Nat.add_zero] using hj
    | succ s ih =>
      exact (k_lineage_step nba hne htotal w R (by omega) ⟨p s, hp s⟩ ih
        ⟨p (s + 1), hp (s + 1)⟩ (hedge s) (hnm s)).1
  have hng : ∀ s, k ∉ (prune (step nba ((pipeSeq nba hne htotal w (t + s)).comp)
      (w (t + s)))).green := by
    intro s
    exact (k_lineage_step nba hne htotal w R (by omega) ⟨p s, hp s⟩ (hrank s)
      ⟨p (s + 1), hp (s + 1)⟩ (hedge s) (hnm s)).2
  have hfreq : ∃ᶠ i in atTop,
      k ∈ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).green ∧ i ≥ t :=
    R.hgreen.and_eventually (Filter.eventually_atTop.mpr ⟨t, fun i hi => hi⟩)
  obtain ⟨i, hgi, hit⟩ := hfreq.exists
  have hcontra := hng (i - t)
  rw [show t + (i - t) = i from by omega] at hcontra
  exact hcontra hgi

/-- **Left-side no-entry** (thesis det:1878–1898): a state of a set at or left
    of the bad left neighbour lands at or left of the next bad left
    neighbour. -/
theorem left_no_entry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {l : ℕ} (hl : goodLeft nba hne htotal w k t (le_trans R.hi₀ ht) (R.hlt t ht) = some l)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity) (hjle : (j : ℕ) ≤ l)
    {q : Q} (hq : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t))
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    ∃ l', goodLeft nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) = some l'
      ∧ (j' : ℕ) ≤ l' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  -- the bad path and its tail
  obtain ⟨p, hp, hp0, hedge, hnm⟩ := goodLeft_bad nba hne htotal w k t hi1 (R.hlt t ht) hl
  have htail : BadFrom nba hne htotal w (t + 1) (p 1) := by
    refine ⟨fun s => p (s + 1), ?_, rfl, ?_, ?_⟩
    · intro s
      have h1 : t + (s + 1) = (t + 1) + s := by omega
      rw [← h1]
      exact hp (s + 1)
    · intro s
      have h1 : t + (s + 1) = (t + 1) + s := by omega
      have hb1 : p (s + 1) < (pipeSeq nba hne htotal w ((t + 1) + s)).comp.arity := by
        rw [← h1]; exact hp (s + 1)
      have hb2 : p (s + 1 + 1) < (pipeSeq nba hne htotal w ((t + 1) + (s + 1))).comp.arity := by
        rw [show (t + 1) + (s + 1) = t + (s + 1) + 1 from by omega]
        exact hp (s + 1 + 1)
      exact dagEdge_reindex nba hne htotal w h1 (hp (s + 1)) (hp (s + 1 + 1)) hb1 hb2 (hedge (s + 1))
    · intro s
      have h1 : t + (s + 1) = (t + 1) + s := by omega
      have hb1 : p (s + 1) < (pipeSeq nba hne htotal w ((t + 1) + s)).comp.arity := by
        rw [← h1]; exact hp (s + 1)
      have hb2 : p (s + 1 + 1) < (pipeSeq nba hne htotal w ((t + 1) + (s + 1))).comp.arity := by
        rw [show (t + 1) + (s + 1) = t + (s + 1) + 1 from by omega]
        exact hp (s + 1 + 1)
      exact not_dagMarked_reindex nba hne htotal w h1 (hp (s + 1)) (hp (s + 1 + 1)) hb1 hb2 (hnm (s + 1))
  have hl_r : l < (rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) :=
    goodLeft_lt nba hne htotal w k t hi1 (R.hlt t ht) hl
  have hl_lt : l < (pipeSeq nba hne htotal w t).comp.arity := by
    have h2 := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  -- the rank-`k` child position and the k-slot
  have hp_k : 2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
    rw [step_length]
    have := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  have hrank_k : ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[
      2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1]'hp_k).r = k := by
    rw [step_entry_rightChild nba _ (w t) _ hp_k]
    exact rankIdx_spec nba hne htotal w k t hi1 (R.hlt t ht)
  have huniq : ∀ (a b : ℕ)
      (ha : a < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length)
      (hb : b < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
      ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[a]'ha).r
        = ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[b]'hb).r → a = b := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (show ((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).map (·.r)).Pairwise (· ≠ ·)
        from step_ranks_nodup_gen nba _ (w t))
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt (by
          rw [List.getElem_map, List.getElem_map]; exact hab)
    · exact hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt (by
          rw [List.getElem_map, List.getElem_map]; exact hab.symm)
  have hkSl_lt : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length :=
    (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  -- the nonaccepting successor of the bad left neighbour
  have hpl : (⟨p 0, hp 0⟩ : Fin (pipeSeq nba hne htotal w (t + 0)).comp.arity)
      = (⟨l, by rw [show t + 0 = t from rfl]; exact hl_lt⟩ :
          Fin (pipeSeq nba hne htotal w (t + 0)).comp.arity) := Fin.ext hp0
  have hedge0 : dagEdge nba hne htotal w (t + 0) ⟨l, hl_lt⟩ ⟨p 1, hp 1⟩ := by
    rw [← hpl]
    exact hedge 0
  have hnm0 : ¬ dagMarked nba hne htotal w (t + 0) ⟨l, hl_lt⟩ ⟨p 1, hp 1⟩ := by
    rw [← hpl]
    exact hnm 0
  obtain ⟨q_l, hq_l_piece, hq_l_F⟩ :=
    exists_nacc_of_not_marked nba hne htotal w (t + 0) ⟨l, hl_lt⟩ ⟨p 1, hp 1⟩ hedge0 hnm0
  have hq_l_rc : q_l ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) ⟨l, hl_lt⟩ (w t) :=
    ⟨hq_l_piece.1, hq_l_F⟩
  -- the (2l+1)-th step entry carries q_l
  have hpEl : 2 * l + 1 < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
    rw [step_length]
    have := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  have hqE_l : q_l ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * l + 1]'hpEl).s := by
    rw [step_entry_rightChild nba _ (w t) ⟨l, hl_lt⟩ hpEl]
    exact hq_l_rc
  have hne_l : ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * l + 1]'hpEl).s.Nonempty :=
    ⟨q_l, hqE_l⟩
  -- p 1 is the group of the (2l+1)-survivor
  obtain ⟨u_l, hu_l, hcount_l, hp1_eq⟩ :=
    target_pos_eq_grp_count nba hne htotal w hpEl hqE_l ⟨p 1, hp 1⟩ hq_l_piece.2
  have hp1_eq' : p 1 = ((sp.grp ⟨u_l, hu_l⟩ : ℕ)) := hp1_eq
  -- the count comparison: count(2l+1) ≤ kSlot
  have hu_l_le : u_l ≤ (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _) := by
    rw [hcount_l]
    exact count_le_kSlot_of_nonempty_lt (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
      (step_pairwise_disjoint nba _ (w t))
      (2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1) hp_k hrank_k
      huniq (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hkSl_lt hslot
      hpEl hne_l (by have := hl_r; omega)
  -- p 1 ≤ r_{t+1}
  have hp1_le_r : (p 1 : ℕ) ≤ (rankIdx nba hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) : Fin _) := by
    rw [hp1_eq', rankIdx_succ_eq_grp_kSlot nba hne htotal w R ht]
    exact sp.mono ⟨u_l, hu_l⟩
      (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hu_l_le
  rcases lt_or_eq_of_le hp1_le_r with hp1_lt_r | hp1_eq_r
  · -- p 1 below r_{t+1}: it is a candidate bad-start, so ≤ l'
    have hp1_cand : (p 1) ∈ goodLeftCand nba hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega)) := by
      rw [goodLeftCand, Finset.mem_filter, Finset.mem_range]
      exact ⟨hp1_lt_r, htail⟩
    obtain ⟨l', hl'⟩ : ∃ l', goodLeft nba hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega)) = some l' := by
      cases hgl : goodLeft nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) with
      | none =>
        rw [goodLeft_none_iff nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega))] at hgl
        exact absurd hp1_cand (by rw [hgl]; simp)
      | some l' => exact ⟨l', rfl⟩
    have hp1_le_l' := goodLeft_mem_bounds nba hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) hl' hp1_cand
    -- q's child and its target identification
    have hq' : q ∈ leftChild nba ((pipeSeq nba hne htotal w t).comp) j (w t)
        ∨ q ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t) := by
      have hqq := hq
      rw [reducedSucc_eq_leftChild_union_rightChild] at hqq
      exact hqq
    have hchild : (∃ (hpE : 2 * (j : ℕ)
          < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
        q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * (j : ℕ)]'hpE).s)
      ∨ (∃ (hpE : 2 * (j : ℕ) + 1
          < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
        q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * (j : ℕ) + 1]'hpE).s) := by
      rcases hq' with hL | hR
      · have hpE : 2 * (j : ℕ)
            < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
          rw [step_length]; have := j.isLt; omega
        exact Or.inl ⟨hpE, by rw [step_entry_leftChild nba _ (w t) j hpE]; exact hL⟩
      · have hpE : 2 * (j : ℕ) + 1
            < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
          rw [step_length]; have := j.isLt; omega
        exact Or.inr ⟨hpE, by rw [step_entry_rightChild nba _ (w t) j hpE]; exact hR⟩
    rcases hchild with ⟨hpE, hqE⟩ | ⟨hpE, hqE⟩
    · obtain ⟨u_q, hu_q, hcount_q, hj'_eq⟩ :=
        target_pos_eq_grp_count nba hne htotal w hpE hqE j' hqj'
      have huq_le : u_q ≤ u_l := by
        rw [hcount_q, hcount_l]
        rcases lt_or_eq_of_le (by omega : 2 * (j : ℕ) ≤ 2 * l + 1) with hlt | heq
        · exact le_of_lt (filter_nonempty_position_lt _ _ _ hpE hpEl hlt ⟨q, hqE⟩)
        · rw [heq]
      have hj'_le : (j' : ℕ) ≤ (p 1 : ℕ) := by
        rw [hj'_eq, hp1_eq']
        exact sp.mono ⟨u_q, hu_q⟩ ⟨u_l, hu_l⟩ huq_le
      exact ⟨l', hl', by omega⟩
    · obtain ⟨u_q, hu_q, hcount_q, hj'_eq⟩ :=
        target_pos_eq_grp_count nba hne htotal w hpE hqE j' hqj'
      have huq_le : u_q ≤ u_l := by
        rw [hcount_q, hcount_l]
        rcases lt_or_eq_of_le (by omega : 2 * (j : ℕ) + 1 ≤ 2 * l + 1) with hlt | heq
        · exact le_of_lt (filter_nonempty_position_lt _ _ _ hpE hpEl hlt ⟨q, hqE⟩)
        · rw [heq]
      have hj'_le : (j' : ℕ) ≤ (p 1 : ℕ) := by
        rw [hj'_eq, hp1_eq']
        exact sp.mono ⟨u_q, hu_q⟩ ⟨u_l, hu_l⟩ huq_le
      exact ⟨l', hl', by omega⟩
  · -- p 1 = r_{t+1}: the rank-k set lies on the bad path — contradiction
    exfalso
    have hp1_rank : (((pipeSeq nba hne htotal w (t + 1)).comp).rank
        (⟨p 1, hp 1⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) : ℕ) = k := by
      rw [show (⟨p 1, hp 1⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
          = (rankIdx nba hne htotal w k (t + 1) (by omega)
              (R.hlt (t + 1) (by omega)) : Fin _) from Fin.ext hp1_eq_r]
      exact rankIdx_spec nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega))
    exact not_badFrom_of_rank_eq_k nba hne htotal w R (by omega)
      (⟨p 1, hp 1⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) hp1_rank htail

/-- Reachability along unmarked run-DAG edges (no rank condition — the
    prefix tree of an unmarked run-DAG path). -/
inductive UReach [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (t j₀ : ℕ) : ℕ → ℕ → Prop
  | zero (hb : j₀ < (pipeSeq nba hne htotal w t).comp.arity) :
      UReach nba hne htotal w t j₀ 0 j₀
  | step {s j j'} (h : UReach nba hne htotal w t j₀ s j)
      (hb : j < (pipeSeq nba hne htotal w (t + s)).comp.arity)
      (hb' : j' < (pipeSeq nba hne htotal w (t + (s + 1))).comp.arity)
      (hedge : dagEdge nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩)
      (hnm : ¬ dagMarked nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩) :
      UReach nba hne htotal w t j₀ (s + 1) j'

/-- The relation between consecutive positions of an unmarked path. -/
def URel [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (t : ℕ) (s j j' : ℕ) : Prop :=
  ∃ (hb : j < (pipeSeq nba hne htotal w (t + s)).comp.arity)
    (hb' : j' < (pipeSeq nba hne htotal w (t + (s + 1))).comp.arity),
    dagEdge nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩
    ∧ ¬ dagMarked nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩

lemma UReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {t j₀ : ℕ} {s j : ℕ}
    (h : UReach nba hne htotal w t j₀ s j) :
    j < (pipeSeq nba hne htotal w (t + s)).comp.arity := by
  induction h with
  | zero hb => exact hb
  | step h hb hb' hedge hnm ih => exact hb'

lemma UReach.start [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {t j₀ j : ℕ}
    (h : UReach nba hne htotal w t j₀ 0 j) :
    j = j₀ := by
  cases h with
  | zero hb => rfl

/-- A finite unmarked run-DAG path of length `S` from level `i`. -/
def UnmarkedRun [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i S : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ (hp : ∀ r ≤ S, p r < (pipeSeq nba hne htotal w (i + r)).comp.arity),
    (∀ r (hr : r < S), dagEdge nba hne htotal w (i + r) ⟨p r, hp r (Nat.le_of_lt hr)⟩
      ⟨p (r + 1), hp (r + 1) (by omega)⟩)
    ∧ (∀ r (hr : r < S), ¬ dagMarked nba hne htotal w (i + r) ⟨p r, hp r (Nat.le_of_lt hr)⟩
      ⟨p (r + 1), hp (r + 1) (by omega)⟩)

/-- **The uniform unmarked bound** (thesis det:1888–1898, the `i'` of
    `lem:goodpieces`): for any time `i ≥ i₀`, there is a length `S` such that
    no unmarked run-DAG path of length `S` starts in `good(i)` (the interval
    `(l_i, r_i]`).  König over the finitely many starting positions. -/
theorem unmarked_length_bound [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {i : ℕ} (hi : i₀ ≤ i) (hi1 : 1 ≤ i) :
    ∃ S, ∀ (p : ℕ → ℕ),
      p 0 ≤ ((rankIdx nba hne htotal w k i hi1 (R.hlt i hi) : Fin _) : ℕ) →
      (∀ l, goodLeft nba hne htotal w k i hi1 (R.hlt i hi) = some l → l < p 0) →
      ¬ UnmarkedRun nba hne htotal w i S p := by
  by_contra hcon
  push Not at hcon
  -- König over the unmarked-path prefix tree
  set S : ℕ → Set ℕ := fun s => {j | ∃ j₀ : ℕ, j₀ ≤ ((rankIdx nba hne htotal w k i hi1
      (R.hlt i hi) : Fin _) : ℕ) ∧ (∀ l, goodLeft nba hne htotal w k i hi1
        (R.hlt i hi) = some l → l < j₀) ∧ UReach nba hne htotal w i j₀ s j} with hSdef
  have hS : ∀ s, (S s).Nonempty := by
    intro s
    obtain ⟨p, hp0r, hp0l, hunm⟩ := hcon s
    obtain ⟨hp, heds, hnms⟩ := hunm
    have hbuild : ∀ s' ≤ s, UReach nba hne htotal w i (p 0) s' (p s') := by
      intro s'
      induction s' with
      | zero => intro _; exact .zero (hp 0 (by omega))
      | succ s' ih =>
        intro hs'
        exact .step (ih (by omega)) (hp s' (by omega)) (hp (s' + 1) (by omega))
          (heds s' (by omega)) (hnms s' (by omega))
    exact ⟨p s, p 0, hp0r, hp0l, hbuild s le_rfl⟩
  have hSfin : ∀ s, (S s).Finite := by
    intro s
    refine Set.Finite.subset (Finset.finite_toSet
      (Finset.range ((pipeSeq nba hne htotal w (i + s)).comp.arity + 1))) ?_
    rintro j ⟨j₀, -, -, h⟩
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_of_lt (h.bound nba hne htotal w))
  have hR : ∀ s j', j' ∈ S (s + 1) → ∃ j ∈ S s, URel nba hne htotal w i s j j' := by
    rintro s j' ⟨j₀, hj₀r, hj₀l, hreach⟩
    cases hreach with
    | step h hb hb' hedge hnm =>
      exact ⟨_, ⟨j₀, hj₀r, hj₀l, h⟩, hb, hb', hedge, hnm⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite S (URel nba hne htotal w i) hS hSfin hR
  -- the chain is an infinite unmarked path starting in the interval
  obtain ⟨j₀, hj₀r, hj₀l, h0⟩ := hfS 0
  have hf0 : f 0 = j₀ := h0.start nba hne htotal w
  have hbad : BadFrom nba hne htotal w i (f 0) := by
    refine ⟨f, ?_, rfl, ?_, ?_⟩
    · intro s
      cases s with
      | zero => exact h0.bound nba hne htotal w
      | succ s' => exact (hfR s').choose_spec.choose
    · intro s
      exact (hfR s).choose_spec.choose_spec.1
    · intro s
      exact (hfR s).choose_spec.choose_spec.2
  rcases lt_trichotomy (f 0) ((rankIdx nba hne htotal w k i hi1 (R.hlt i hi) : Fin _) : ℕ) with
    hlt | heq | hgt
  · -- a bad path from below `r_i`: `goodLeft` maximality
    have hmem : f 0 ∈ goodLeftCand nba hne htotal w k i hi1 (R.hlt i hi) := by
      rw [goodLeftCand, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, hbad⟩
    obtain ⟨l, hl⟩ : ∃ l, goodLeft nba hne htotal w k i hi1 (R.hlt i hi) = some l := by
      cases hgl : goodLeft nba hne htotal w k i hi1 (R.hlt i hi) with
      | none =>
        rw [goodLeft_none_iff nba hne htotal w k i hi1 (R.hlt i hi)] at hgl
        exact absurd hmem (by rw [hgl]; simp)
      | some l => exact ⟨l, rfl⟩
    have hle := goodLeft_mem_bounds nba hne htotal w k i hi1 (R.hlt i hi) hl hmem
    rw [hf0] at hle
    exact absurd hle (not_le.mpr (hj₀l l hl))
  · -- the rank-`k` set on a bad path
    rw [heq] at hbad
    exact not_badFrom_of_rank_eq_k nba hne htotal w R hi
      (rankIdx nba hne htotal w k i hi1 (R.hlt i hi))
      (rankIdx_spec nba hne htotal w k i hi1 (R.hlt i hi)) hbad
  · -- the interval's right bound
    rw [hf0] at hgt
    exact absurd hj₀r (not_le.mpr hgt)

/-- **A state of the next component has a predecessor in a reduced-successor
    set of the previous component:** the pipeline only filters empty entries
    and unions sets, so every element of a level-`(t+1)` set lies in a
    left/right child of some level-`t` set (reduced successors). -/
lemma pred_of_mem_nextComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {t : ℕ}
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) {q : Q}
    (hq : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    ∃ (j : Fin (pipeSeq nba hne htotal w t).comp.arity) (p : Q),
      p ∈ (pipeSeq nba hne htotal w t).comp.sets j
      ∧ nba.Tr p (w t) q
      ∧ q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t) := by
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hj'_lt : (j' : ℕ) < (normalize (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp)).length := by
    rw [normalize_length, ← msComponentTransition_arity_eq nba _ (w t) hposN]
    exact j'.isLt
  -- the normalized set is the merged entry's set
  have hj'' : (j' : ℕ) < (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length := by
    rw [← normalize_length]
    exact hj'_lt
  have hmerged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨(j' : ℕ), by rw [← mergeSlice_length]; exact hj''⟩).s := by
    have h1 : q ∈ ((mergeSlice (prune (step nba
        ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp)[(j' : ℕ)]'hj'').s := by
      have h2 : ((normalize (mergeSlice (prune (step nba
          ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp))[(j' : ℕ)]'
            (by rw [normalize_length]; exact hj'')).s
          = ((mergeSlice (prune (step nba
            ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp)[(j' : ℕ)]'hj'').s :=
        normalize_get_s _ _ hj''
      rw [← h2]
      exact hq
    rw [mergeSlice_getElem sp ⟨(j' : ℕ), by rw [← mergeSlice_length]; exact hj''⟩ hj''] at h1
    exact h1
  obtain ⟨u, -, hqu⟩ := (mem_mergedEntry_s sp
    ⟨(j' : ℕ), by rw [← mergeSlice_length]; exact hj''⟩ q).mp hmerged
  -- the pruned entry has a nonempty step source
  obtain ⟨pE, hpE, -, hsets, -⟩ :=
    slice_source_count (step nba ((pipeSeq nba hne htotal w t).comp) (w t)) (u : ℕ) u.isLt
  have hqstep : q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).get
      ⟨pE, hpE⟩).s := by
    rw [hsets, List.get_eq_getElem]
    exact hqu
  -- the step source is a left/right child of some parent
  rcases step_entry_shape nba ((pipeSeq nba hne htotal w t).comp) (w t)
      ((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).get ⟨pE, hpE⟩)
      (List.get_mem _ _) with ⟨m, heq⟩ | ⟨m, heq⟩
  · have hqred : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) m (w t) := by
      have hmem : q ∈ leftChild nba ((pipeSeq nba hne htotal w t).comp) m (w t) := by
        rw [heq] at hqstep
        exact hqstep
      exact hmem.1
    have himg : q ∈ nba.setImage ((pipeSeq nba hne htotal w t).comp.sets m) (w t) := hqred.1
    rw [LTS.mem_setImage] at himg
    obtain ⟨p₀, hp₀, htr₀⟩ := himg
    exact ⟨m, p₀, hp₀, htr₀, hqred⟩
  · have hqred : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) m (w t) := by
      have hmem : q ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) m (w t) := by
        rw [heq] at hqstep
        exact hqstep
      exact hmem.1
    have himg : q ∈ nba.setImage ((pipeSeq nba hne htotal w t).comp.sets m) (w t) := hqred.1
    rw [LTS.mem_setImage] at himg
    obtain ⟨p₀, hp₀, htr₀⟩ := himg
    exact ⟨m, p₀, hp₀, htr₀, hqred⟩

/-- The next level has a bad left neighbour whenever the current one does. -/
lemma goodLeft_succ_some [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {l : ℕ} (hl : goodLeft nba hne htotal w k t (le_trans R.hi₀ ht) (R.hlt t ht) = some l) :
    ∃ l', goodLeft nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) = some l' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  obtain ⟨p, hp, hp0, hedge, hnm⟩ := goodLeft_bad nba hne htotal w k t hi1 (R.hlt t ht) hl
  have hl_lt : l < (pipeSeq nba hne htotal w t).comp.arity := by
    have h := goodLeft_lt nba hne htotal w k t hi1 (R.hlt t ht) hl
    have h2 := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  have hpl : (⟨p 0, hp 0⟩ : Fin (pipeSeq nba hne htotal w (t + 0)).comp.arity)
      = (⟨l, by rw [show t + 0 = t from rfl]; exact hl_lt⟩ :
          Fin (pipeSeq nba hne htotal w (t + 0)).comp.arity) := Fin.ext hp0
  have hedge0 : dagEdge nba hne htotal w (t + 0) ⟨l, hl_lt⟩ ⟨p 1, hp 1⟩ := by
    rw [← hpl]
    exact hedge 0
  obtain ⟨q, hqpiece⟩ := hedge0
  obtain ⟨l', hl', -⟩ :=
    left_no_entry nba hne htotal w R ht hl ⟨l, hl_lt⟩ le_rfl hqpiece.1 ⟨p 1, hp 1⟩ hqpiece.2
  exact ⟨l', hl'⟩

/-- **The good-set predecessor:** every state in `good(t+1)` has a predecessor
    in `good(t)` whose successor-set edge stays inside the interval. -/
lemma good_pred [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {q : Q}
    (hq : q ∈ goodSet nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega))) :
    ∃ (j : Fin (pipeSeq nba hne htotal w t).comp.arity) (p : Q),
      p ∈ (pipeSeq nba hne htotal w t).comp.sets j
      ∧ p ∈ goodSet nba hne htotal w k t (le_trans R.hi₀ ht) (R.hlt t ht)
      ∧ nba.Tr p (w t) q
      ∧ q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t) := by
  obtain ⟨j', hcond', hj'r, hqj'⟩ := hq
  obtain ⟨j, p, hpj, htr, hqred⟩ := pred_of_mem_nextComp nba hne htotal w j' hqj'
  refine ⟨j, p, hpj, ⟨j, ?_, ?_, hpj⟩, htr, hqred⟩
  · intro l hl
    by_contra hle
    push Not at hle
    obtain ⟨l', hl', hle'⟩ := left_no_entry nba hne htotal w R ht hl j hle hqred j' hqj'
    exact absurd (hcond' l' hl') (not_lt.mpr hle')
  · by_contra hcon
    push Not at hcon
    exact absurd (right_no_entry nba hne htotal w R ht j hcon hqred j' hqj')
      (not_lt.mpr hj'r)


/-- **The path half of `lem:goodpieces`** (thesis det:1900–1913): with a length
    `S` witnessing `unmarked_length_bound`, every state of `good(i + S)` is
    reached from some state of `good(i)` by a run segment of length `S` that
    visits an accepting state. -/
theorem good_reach [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {i : ℕ} (hi : i₀ ≤ i) (hi1 : 1 ≤ i)
    {S : ℕ}
    (hS : ∀ (p : ℕ → ℕ),
      p 0 ≤ ((rankIdx nba hne htotal w k i hi1 (R.hlt i hi) : Fin _) : ℕ) →
      (∀ l, goodLeft nba hne htotal w k i hi1 (R.hlt i hi) = some l → l < p 0) →
      ¬ UnmarkedRun nba hne htotal w i S p)
    {q : Q}
    (hq : q ∈ goodSet nba hne htotal w k (i + S) (by omega) (R.hlt (i + S) (by omega))) :
    ∃ (p : Q), p ∈ goodSet nba hne htotal w k i hi1 (R.hlt i hi) ∧
      ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
        (∀ r < S, nba.Tr (qs r) (w (i + r)) (qs (r + 1))) ∧
        ∃ r < S, qs (r + 1) ∈ nba.accept := by
  let G : ℕ → Set Q := fun r =>
    goodSet nba hne htotal w k (i + r) (by omega) (R.hlt (i + r) (by omega))
  let RR : ℕ → Q → Q → Prop := fun r p q' =>
    ∃ j : Fin (pipeSeq nba hne htotal w (i + r)).comp.arity,
      p ∈ (pipeSeq nba hne htotal w (i + r)).comp.sets j
      ∧ q' ∈ reducedSucc nba ((pipeSeq nba hne htotal w (i + r)).comp) j (w (i + r))
      ∧ nba.Tr p (w (i + r)) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    obtain ⟨j, p, hpS, hpG, htr, hred⟩ :=
      good_pred nba hne htotal w R (t := i + r) (by omega) (q := q') hq'
    exact ⟨p, hpG, j, hpS, hred, htr⟩
  obtain ⟨pf, hpf0, hpfS, hpfIP⟩ :=
    ancestor G RR hR S q (by simpa only [G] using hq) 0 (by omega)
  -- the position of each chain state
  have hspec : ∀ r, r ≤ S → ∃ j : Fin (pipeSeq nba hne htotal w (i + r)).comp.arity,
      (∀ l, goodLeft nba hne htotal w k (i + r) (by omega) (R.hlt (i + r) (by omega)) = some l
        → l < (j : ℕ))
      ∧ (j : ℕ) ≤ ((rankIdx nba hne htotal w k (i + r) (by omega)
          (R.hlt (i + r) (by omega)) : Fin _) : ℕ)
      ∧ pf r ∈ (pipeSeq nba hne htotal w (i + r)).comp.sets j := by
    intro r hr
    exact hpfIP.inS r (by omega) hr
  choose pos hpos using hspec
  let Qpos : ℕ → ℕ := fun r => if hr : r ≤ S then (pos r hr : ℕ) else 0
  have hQpos : ∀ r (hr : r ≤ S), Qpos r = (pos r hr : ℕ) := by
    intro r hr
    simp only [Qpos]
    rw [dif_pos hr]
  refine ⟨pf 0, hpf0, pf, rfl, hpfS, ?_, ?_⟩
  · intro r hr
    exact (hpfIP.step r (by omega) hr).choose_spec.2.2
  · by_contra hnoacc
    push Not at hnoacc
    have hbound : ∀ r ≤ S, Qpos r < (pipeSeq nba hne htotal w (i + r)).comp.arity := by
      intro r hr
      rw [hQpos r hr]
      exact (pos r hr).isLt
    have hpath : UnmarkedRun nba hne htotal w i S Qpos := by
      refine ⟨hbound, ?_, ?_⟩
      · intro r hr
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((pipeSeq nba hne htotal w (i + r)).comp).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        have hQR : (⟨Qpos r, hbound r (Nat.le_of_lt hr)⟩ :
            Fin (pipeSeq nba hne htotal w (i + r)).comp.arity) = pos r (by omega) :=
          Fin.ext (hQpos r (by omega))
        have hQT : (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
            Fin (pipeSeq nba hne htotal w (i + (r + 1))).comp.arity) = pos (r + 1) (by omega) :=
          Fin.ext (hQpos (r + 1) (by omega))
        rw [hQR, hQT]
        refine ⟨pf (r + 1), ?_, ?_⟩
        · rw [huniq]
          exact (hpfIP.step r (by omega) hr).choose_spec.2.1
        · exact (hpos (r + 1) (by omega)).2.2
      · intro r hr hmarked
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((pipeSeq nba hne htotal w (i + r)).comp).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        have hQR : (⟨Qpos r, hbound r (Nat.le_of_lt hr)⟩ :
            Fin (pipeSeq nba hne htotal w (i + r)).comp.arity) = pos r (by omega) :=
          Fin.ext (hQpos r (by omega))
        have hQT : (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
            Fin (pipeSeq nba hne htotal w (i + (r + 1))).comp.arity) = pos (r + 1) (by omega) :=
          Fin.ext (hQpos (r + 1) (by omega))
        rw [hQR, hQT] at hmarked
        refine hnoacc r hr (hmarked ?_)
        refine ⟨?_, ?_⟩
        · rw [huniq]
          exact (hpfIP.step r (by omega) hr).choose_spec.2.1
        · exact (hpos (r + 1) (by omega)).2.2
    refine hS Qpos ?_ ?_ hpath
    · rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).2.1
    · intro l hl
      rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).1 l hl

/-- **`lem:goodpieces`** (thesis det:1849–1913): for every time `i ≥ i₀` there
    is a strictly positive length `S` such that every state of `good(i + S)`
    is reached from a state of `good(i)` by a run segment of length `S` that
    visits an accepting state. -/
theorem goodpieces [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {i : ℕ} (hi : i₀ ≤ i) (hi1 : 1 ≤ i) :
    ∃ S, 0 < S ∧
      ∀ q ∈ goodSet nba hne htotal w k (i + S) (by omega) (R.hlt (i + S) (by omega)),
        ∃ (p : Q), p ∈ goodSet nba hne htotal w k i hi1 (R.hlt i hi) ∧
          ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
            (∀ r < S, nba.Tr (qs r) (w (i + r)) (qs (r + 1))) ∧
            ∃ r < S, qs (r + 1) ∈ nba.accept := by
  obtain ⟨S, hS⟩ := unmarked_length_bound nba hne htotal w R hi hi1
  have hSpos : 0 < S := by
    by_contra hcon
    push Not at hcon
    have hzero : S = 0 := by omega
    subst hzero
    refine hS (fun _ => ((rankIdx nba hne htotal w k i hi1 (R.hlt i hi) : Fin _) : ℕ))
      le_rfl (fun l hl => goodLeft_lt nba hne htotal w k i hi1 (R.hlt i hi) hl) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have : r = 0 := by omega
      subst this
      exact (rankIdx nba hne htotal w k i hi1 (R.hlt i hi)).isLt
    · intro r hr
      omega
    · intro r hr
      omega
  exact ⟨S, hSpos, fun q hq => good_reach nba hne htotal w R hi hi1 hS hq⟩


/-- A finite NBA run segment from `p` to `q` over the levels
    `base, …, base + len - 1`. -/
def RunSeg [Fintype Q] (nba : NA.Buchi Q Symbol) (w : Cslib.ωSequence Symbol)
    (base len : ℕ) (p q : Q) : Prop :=
  ∃ qs : ℕ → Q, qs 0 = p ∧ qs len = q
    ∧ ∀ r < len, nba.Tr (qs r) (w (base + r)) (qs (r + 1))

/-- A finite NBA run segment that VISITS an accepting state. -/
def RunSegAcc [Fintype Q] (nba : NA.Buchi Q Symbol) (w : Cslib.ωSequence Symbol)
    (base len : ℕ) (p q : Q) : Prop :=
  ∃ qs : ℕ → Q, qs 0 = p ∧ qs len = q
    ∧ (∀ r < len, nba.Tr (qs r) (w (base + r)) (qs (r + 1)))
    ∧ ∃ r < len, qs (r + 1) ∈ nba.accept

/-- **Every state of the macro-state at time `t` is reachable from a start
    state** by a run segment over the first `t` letters (the DAG reverse
    induction through `pred_of_mem_nextComp`). -/
lemma reach_from_start [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (t : ℕ)
    {q : Q} {j : Fin (pipeSeq nba hne htotal w t).comp.arity}
    (hq : q ∈ (pipeSeq nba hne htotal w t).comp.sets j) :
    ∃ p ∈ nba.start, RunSeg nba w 0 t p q := by
  let G : ℕ → Set Q := fun r => {q | ∃ j, q ∈ (pipeSeq nba hne htotal w r).comp.sets j}
  let RR : ℕ → Q → Q → Prop := fun r p q' => nba.Tr p (w r) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    obtain ⟨j', hj'⟩ := hq'
    obtain ⟨j, p, hp, htr, -⟩ := pred_of_mem_nextComp nba hne htotal w j' hj'
    exact ⟨p, ⟨j, hp⟩, htr⟩
  obtain ⟨pf, hpf0, hpft, hpfIP⟩ := ancestor G RR hR t q ⟨j, hq⟩ 0 (by omega)
  refine ⟨pf 0, ?_, pf, rfl, hpft, ?_⟩
  · obtain ⟨j0, hj0⟩ := hpf0
    exact hj0
  · intro r hr
    simpa only [Nat.zero_add] using hpfIP.step r (by omega) hr

section Ck

variable [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
  (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
  (w : Cslib.ωSequence Symbol) {k i₀ : ℕ} (R : Regime nba hne htotal w k i₀)

/-- The `goodpieces` length at a time `(i, hi, hi1)`. -/
noncomputable def ckLen (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) : ℕ :=
  (goodpieces nba hne htotal w R hi hi1).choose

lemma ckLen_pos (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) : 0 < ckLen nba hne htotal w R i hi hi1 :=
  (Classical.choose_spec (goodpieces nba hne htotal w R hi hi1)).1

lemma ckLen_spec (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) {q : Q}
    (hq : q ∈ goodSet nba hne htotal w k (i + ckLen nba hne htotal w R i hi hi1)
      (by omega) (R.hlt (i + ckLen nba hne htotal w R i hi hi1) (by omega))) :
    ∃ p ∈ goodSet nba hne htotal w k i hi1 (R.hlt i hi),
      RunSegAcc nba w i (ckLen nba hne htotal w R i hi hi1) p q :=
  (Classical.choose_spec (goodpieces nba hne htotal w R hi hi1)).2 q hq

/-- The checkpoint-time carrier: a time together with its regime proofs. -/
noncomputable def ckTimesAux (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) :
    ℕ → {t : ℕ // i₀ ≤ t ∧ 1 ≤ t} :=
  Nat.rec ⟨i, hi, hi1⟩ (fun _ t =>
    ⟨t.1 + ckLen nba hne htotal w R t.1 t.2.1 t.2.2, by refine ⟨by omega, by omega⟩⟩)

/-- The checkpoint times: `ts 0 = i`, `ts (j+1) = ts j + ckLen (ts j)`. -/
noncomputable def ckTimes (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) : ℕ → ℕ :=
  fun j => (ckTimesAux nba hne htotal w R i hi hi1 j).1

lemma ckTimes_zero (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) :
    ckTimes nba hne htotal w R i hi hi1 0 = i := rfl

lemma ckTimes_ge (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    i₀ ≤ ckTimes nba hne htotal w R i hi hi1 j :=
  (ckTimesAux nba hne htotal w R i hi hi1 j).2.1

lemma ckTimes_one_le (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    1 ≤ ckTimes nba hne htotal w R i hi hi1 j :=
  (ckTimesAux nba hne htotal w R i hi hi1 j).2.2

lemma ckTimes_succ (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    ckTimes nba hne htotal w R i hi hi1 (j + 1)
      = ckTimes nba hne htotal w R i hi hi1 j
        + ckLen nba hne htotal w R (ckTimes nba hne htotal w R i hi hi1 j)
            (ckTimes_ge nba hne htotal w R i hi hi1 j)
            (ckTimes_one_le nba hne htotal w R i hi hi1 j) := rfl

lemma ckTimes_mono (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    ckTimes nba hne htotal w R i hi hi1 j < ckTimes nba hne htotal w R i hi hi1 (j + 1) := by
  rw [ckTimes_succ]
  have := ckLen_pos nba hne htotal w R (ckTimes nba hne htotal w R i hi hi1 j)
    (ckTimes_ge nba hne htotal w R i hi hi1 j) (ckTimes_one_le nba hne htotal w R i hi hi1 j)
  omega

lemma ckTimes_le_add (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    j ≤ ckTimes nba hne htotal w R i hi hi1 j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [ckTimes_succ]
    have := ckLen_pos nba hne htotal w R (ckTimes nba hne htotal w R i hi hi1 j)
      (ckTimes_ge nba hne htotal w R i hi hi1 j) (ckTimes_one_le nba hne htotal w R i hi hi1 j)
    omega

end Ck

/-- **The checkpoint-DAG König construction** (thesis det:1916–1951): with the
    `goodpieces` checkpoint times, König's lemma over the run segments yields
    an accepting run of the NBA. -/
theorem exists_accepting_run [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) :
    ∃ ss : Cslib.ωSequence Q, nba.Run w ss ∧ ∃ᶠ n in atTop, ss n ∈ nba.accept := by
  let ts : ℕ → ℕ := ckTimes nba hne htotal w R i₀ le_rfl R.hi₀
  have hts0 : ts 0 = i₀ := ckTimes_zero nba hne htotal w R i₀ le_rfl R.hi₀
  have hts_ge : ∀ j, i₀ ≤ ts j := fun j => ckTimes_ge nba hne htotal w R i₀ le_rfl R.hi₀ j
  have hts_one : ∀ j, 1 ≤ ts j := fun j => ckTimes_one_le nba hne htotal w R i₀ le_rfl R.hi₀ j
  have hts_succ : ∀ j, ts (j + 1) = ts j + ckLen nba hne htotal w R (ts j)
      (hts_ge j) (hts_one j) := fun j => ckTimes_succ nba hne htotal w R i₀ le_rfl R.hi₀ j
  have hts_mono : ∀ j, ts j < ts (j + 1) :=
    fun j => ckTimes_mono nba hne htotal w R i₀ le_rfl R.hi₀ j
  have hts_le : ∀ j, j ≤ ts j := fun j => ckTimes_le_add nba hne htotal w R i₀ le_rfl R.hi₀ j
  -- the checkpoint levels (level 0 = start, level j+1 = good(ts j))
  let G : ℕ → Set Q := fun j => if j = 0 then nba.start
    else goodSet nba hne htotal w k (ts (j - 1)) (hts_one (j - 1)) (R.hlt (ts (j - 1)) (hts_ge (j - 1)))
  -- the checkpoint relation
  let RR : ℕ → Q → Q → Prop := fun j p q => if j = 0
    then RunSeg nba w 0 i₀ p q ∧ p ∈ nba.start
    else RunSegAcc nba w (ts (j - 1)) (ckLen nba hne htotal w R (ts (j - 1))
      (hts_ge (j - 1)) (hts_one (j - 1))) p q
  have hG0 : G 0 = nba.start := by dsimp only [G]; rw [if_pos rfl]
  have hGsucc : ∀ j, G (j + 1) = goodSet nba hne htotal w k (ts j)
      (hts_one j) (R.hlt (ts j) (hts_ge j)) := by
    intro j
    have hjm : (j + 1) - 1 = j := by omega
    dsimp only [G]
    rw [if_neg (by omega : ¬ (j + 1 = 0)), hjm]
  have hRR0 : ∀ p q, RR 0 p q ↔ RunSeg nba w 0 i₀ p q ∧ p ∈ nba.start := by
    intro p q; dsimp only [RR]; rw [if_pos rfl]
  have hRRsucc : ∀ j p q, RR (j + 1) p q ↔ RunSegAcc nba w (ts j)
      (ckLen nba hne htotal w R (ts j) (hts_ge j) (hts_one j)) p q := by
    intro j p q
    have hjm : (j + 1) - 1 = j := by omega
    dsimp only [RR]
    rw [if_neg (by omega : ¬ (j + 1 = 0)), hjm]
  have hS : ∀ j, (G j).Nonempty := by
    intro j
    rcases j with _ | j'
    · rw [hG0]; exact hne
    · rw [hGsucc j']
      exact goodSet_nonempty nba hne htotal w k _ (hts_one j') (R.hlt _ (hts_ge j'))
  haveI : Finite Q := Finite.of_fintype Q
  have hSfin : ∀ j, (G j).Finite := fun j => (G j).toFinite
  have hR : ∀ j q', q' ∈ G (j + 1) → ∃ p ∈ G j, RR j p q' := by
    intro j q' hq'
    rw [hGsucc j] at hq'
    rcases j with _ | j'
    · obtain ⟨jp, hcond', hb', hmem'⟩ := hq'
      obtain ⟨p, hpstart, hrun⟩ := reach_from_start nba hne htotal w i₀ hmem'
      exact ⟨p, by rw [hG0]; exact hpstart, (hRR0 p q').mpr ⟨hrun, hpstart⟩⟩
    · obtain ⟨p, hpG, hrun⟩ := ckLen_spec nba hne htotal w R (ts j')
        (hts_ge j') (hts_one j') hq' 
      exact ⟨p, by rw [hGsucc j']; exact hpG, (hRRsucc j' p q').mpr hrun⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite G RR hS hSfin hR
  -- the first segment (start to `f 1`)
  obtain ⟨⟨segFun0, hseg0_0, hseg0_len, hseg0_exec⟩, hseg0_start⟩ :=
    (hRR0 (f 0) (f 1)).mp (hfR 0)
  -- the checkpoint segments
  have hfR' : ∀ j, RunSegAcc nba w (ts j) (ckLen nba hne htotal w R (ts j)
      (hts_ge j) (hts_one j)) (f (j + 1)) (f (j + 2)) :=
    fun j => (hRRsucc j (f (j + 1)) (f (j + 2))).mp (hfR (j + 1))
  choose segFun hsegFun_0 hsegFun_len hsegFun_exec hsegFun_acc using hfR'
  -- absolute-time segment functions
  let sg : ℕ → ℕ → Q := fun j m => if j = 0 then segFun0 m else segFun (j - 1) (m - ts (j - 1))
  have sg_zero : ∀ m, sg 0 m = segFun0 m := by intro m; dsimp only [sg]; rw [if_pos rfl]
  have sg_succ : ∀ j m, sg (j + 1) m = segFun j (m - ts j) := by
    intro j m
    have hjm : (j + 1) - 1 = j := by omega
    dsimp only [sg]
    rw [if_neg (by omega : ¬ (j + 1 = 0)), hjm]
  have sg_exec0 : ∀ m < i₀, nba.Tr (sg 0 m) (w m) (sg 0 (m + 1)) := by
    intro m hm
    simpa only [sg_zero, Nat.zero_add] using hseg0_exec m hm
  have sg_exec : ∀ j m, ts j ≤ m → m < ts (j + 1) →
      nba.Tr (sg (j + 1) m) (w m) (sg (j + 1) (m + 1)) := by
    intro j m hbase htop
    have hlt : m - ts j < ckLen nba hne htotal w R (ts j) (hts_ge j) (hts_one j) := by
      have := hts_succ j; omega
    have hex := hsegFun_exec j (m - ts j) hlt
    rw [sg_succ j m, sg_succ j (m + 1)]
    rw [show ts j + (m - ts j) = m from by omega] at hex
    rw [show m - ts j + 1 = m + 1 - ts j from by omega] at hex
    exact hex
  have sg_bdry0 : sg 0 (ts 0) = sg 1 (ts 0) := by
    rw [sg_zero, sg_succ 0 (ts 0), show ts 0 - ts 0 = 0 from by omega, hsegFun_0 0, hts0,
      hseg0_len]
  have sg_bdry : ∀ j, sg (j + 1) (ts (j + 1)) = sg (j + 2) (ts (j + 1)) := by
    intro j
    rw [sg_succ j (ts (j + 1)), sg_succ (j + 1) (ts (j + 1))]
    rw [show ts (j + 1) - ts j = ckLen nba hne htotal w R (ts j) (hts_ge j) (hts_one j) from by
      have := hts_succ j; omega]
    rw [hsegFun_len j, show ts (j + 1) - ts (j + 1) = 0 from by omega, hsegFun_0 (j + 1)]
  have hts_mono_le : ∀ i j, i ≤ j → ts i ≤ ts j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (hts_mono _))
  -- the run
  have hts_unbdd : ∀ n, ∃ j, n ≤ ts j := fun n => ⟨n, hts_le n⟩
  let segIdx : ℕ → ℕ := fun n => Nat.find (hts_unbdd n)
  have hidx_spec : ∀ n, n ≤ ts (segIdx n) := fun n => Nat.find_spec (hts_unbdd n)
  have hidx_le : ∀ n j, n ≤ ts j → segIdx n ≤ j := fun n j hj => Nat.find_min' (hts_unbdd n) hj
  -- the segment index of `n`
  have segIdx_eq : ∀ n j, segIdx n = j ↔ n ≤ ts j ∧ (j = 0 ∨ ts (j - 1) < n) := by
    intro n j
    constructor
    · intro h
      refine ⟨by rw [← h]; exact hidx_spec n, ?_⟩
      rcases j with _ | j'
      · exact Or.inl rfl
      · refine Or.inr ?_
        by_contra hcon
        push Not at hcon
        have hle : segIdx n ≤ j' := hidx_le n j' hcon
        have hspec := hidx_spec n
        have hmono := hts_mono_le (segIdx n) j' hle
        rw [h] at hmono
        omega
    · rintro ⟨hj, rfl | hjlt⟩
      · apply Nat.le_zero.mp
        exact hidx_le n 0 hj
      · apply le_antisymm
        · exact hidx_le n j hj
        · by_contra hcon
          push Not at hcon
          have hle : segIdx n ≤ j - 1 := by omega
          have hspec := hidx_spec n
          have hmono := hts_mono_le (segIdx n) (j - 1) hle
          omega
  -- boundary: the current segment ends where the next begins
  have sg_bdry_at : ∀ j, 1 ≤ j → sg j (ts j) = sg (j + 1) (ts j) := by
    intro j hj
    rcases j with _ | j'
    · omega
    · rw [sg_succ j' (ts (j' + 1)), sg_succ (j' + 1) (ts (j' + 1))]
      rw [show ts (j' + 1) - ts j' = ckLen nba hne htotal w R (ts j') (hts_ge j') (hts_one j')
        from by have := hts_succ j'; omega]
      rw [hsegFun_len j', show ts (j' + 1) - ts (j' + 1) = 0 from by omega, hsegFun_0 (j' + 1)]
  have sg_bdry_at0 : sg 0 (ts 0) = sg 1 (ts 0) := by
    rw [sg_zero, sg_succ 0 (ts 0), show ts 0 - ts 0 = 0 from by omega, hsegFun_0 0, hts0,
      hseg0_len]
  let run : ℕ → Q := fun n => sg (segIdx n) n
  have hrun0 : run 0 = segFun0 0 := by
    have hidx0 : segIdx 0 = 0 := by
      apply Nat.le_zero.mp
      exact hidx_le 0 0 (by rw [hts0]; exact Nat.zero_le _)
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
        have hnlt : n < i₀ := by rw [hts0] at hnj hnext; omega
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact sg_exec0 n hnlt
      · have hpos : 1 ≤ m := by
          by_contra hcon
          push Not at hcon
          have hsp := hidx_spec n
          rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt
          omega
        have hbase : ts (m - 1) ≤ n := le_of_lt hlt
        have hjj : m - 1 + 1 = m := by omega
        have htop : n < ts (m - 1 + 1) := by
          rw [hjj]
          exact lt_of_lt_of_le (Nat.lt_succ_self n) hnext
        have hs := sg_exec (m - 1) n hbase htop
        rw [hjj] at hs
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact hs
    · push Not at hnext
      have hjeq : n = ts m := by omega
      have hidx1 : segIdx (n + 1) = m + 1 := by
        refine (segIdx_eq (n + 1) (m + 1)).mpr ⟨?_, Or.inr ?_⟩
        · have := hts_mono m; omega
        · have hjj : m + 1 - 1 = m := by omega
          rw [hjj]; omega
      rcases hcase with h0 | hlt
      · rw [h0] at hjeq hidx1
        have hs := sg_exec 0 (ts 0) le_rfl (hts_mono 0)
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq, sg_bdry_at0]
        exact hs
      · have hpos : 1 ≤ m := by
          by_contra hcon
          push Not at hcon
          have hsp := hidx_spec n
          rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt
          omega
        have hs := sg_exec m (ts m) le_rfl (hts_mono m)
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq,
          sg_bdry_at m hpos]
        exact hs
  -- accepting visits are frequent
  have hfreq : ∀ j, ∃ a, ts j < a ∧ a ≤ ts (j + 1) ∧ sg (j + 1) a ∈ nba.accept := by
    intro j
    obtain ⟨r, hr, hacc⟩ := hsegFun_acc j
    refine ⟨ts j + (r + 1), by omega, ?_, ?_⟩
    · have := hts_succ j; omega
    · rw [sg_succ j (ts j + (r + 1)),
        show ts j + (r + 1) - ts j = r + 1 from by omega]
      exact hacc
  refine ⟨run, ⟨?_, ?_⟩, ?_⟩
  · show (run 0 : Q) ∈ nba.start
    rw [hrun0, hseg0_0]
    exact hseg0_start
  · intro n
    exact hrun_trans n
  · change ∃ᶠ n in atTop, run n ∈ nba.accept
    rw [frequently_atTop]
    intro N
    obtain ⟨a, hgt, hle, hacc⟩ := hfreq N
    refine ⟨a, by have := hts_le N; omega, ?_⟩
    have hidx1 : segIdx a = N + 1 := by
      refine (segIdx_eq a (N + 1)).mpr ⟨hle, Or.inr ?_⟩
      have hnm : N + 1 - 1 = N := by omega
      rw [hnm]; omega
    show (run a : Q) ∈ nba.accept
    rw [show run a = sg (segIdx a) a from rfl, hidx1]
    exact hacc
/-- **The k-lineage keeps `k` a component rank:** if at time `i ≥ 1` no rank
    `< k` is active and `k` is not red, then `k < arity i` persists to
    `i + 1`.  Mechanism: `k` survives the prune (not red + in `img(α̂)`), the
    frozen zone has `≥ k` entries with ranks `< k`, so the filter is strictly
    shorter than the slice; the next arity is the slice length. -/
lemma arity_succ_gt_of [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi1 : 1 ≤ i)
    (hno : ∀ r, r < k → r ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).green
      ∪ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red)
    (hk_nred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red)
    (hk_lt : k < (pipeSeq nba hne htotal w i).comp.arity) :
    k < (pipeSeq nba hne htotal w (i + 1)).comp.arity := by
  have hk_bound : k < 2 * Fintype.card Q + 1 := by
    have := Component.arity_le_card (pipeSeq nba hne htotal w i).comp
    omega
  have hdom : k ≤ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank :=
    le_domRank_of_not_active_below _ hno hk_bound
  have hfrozen := frozen_of_arity_geσ nba (identityMergeStrategy Q) (initialMacroState nba hne) w
    (htrans_of_total nba htotal w) k i hi1 hdom (le_of_lt hk_lt)
  have hfrozen' : k ≤ ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.filter
      (fun e : PreEntry Q => e.r < k)).length := by
    simpa only [pipeSeq] using hfrozen
  -- k ∈ img(α̂) (the rank-k right child is a step entry)
  obtain ⟨j, hj⟩ := macroStateSeqσ_rank_density nba (identityMergeStrategy Q) (initialMacroState nba hne)
    w (htrans_of_total nba htotal w) i hi1 k hk_lt
  have hk_hat : k ∈ (pruneWalk (step nba ((pipeSeq nba hne htotal w i).comp) (w i))
      none [] ⟨[], [], []⟩).imgAlphaHat := by
    have hentry := rightChild_rank_is_original nba ((pipeSeq nba hne htotal w i).comp) j (w i)
    have hmem := imgAlphaHat_mem_of_mem (step nba ((pipeSeq nba hne htotal w i).comp) (w i)) _ hentry
    rw [show ((pipeSeq nba hne htotal w i).comp.rank j : ℕ) = k from hj] at hmem
    exact hmem
  -- k survives (not red)
  have hk_slice : k ∈ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.map (·.r) := by
    by_contra hcon
    exact hk_nred ((red_iff (step nba ((pipeSeq nba hne htotal w i).comp) (w i)) k).mpr ⟨hk_hat, hcon⟩)
  -- the filter is strictly shorter (the rank-k entry is dropped)
  have hfilter_lt : ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.filter
      (fun e : PreEntry Q => e.r < k)).length
      < (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.length := by
    by_contra hcon
    push Not at hcon
    have heq : ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.filter
        (fun e : PreEntry Q => e.r < k)).length
        = (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.length := by
      have hle := List.length_filter_le (fun e : PreEntry Q => e.r < k)
        ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice)
      omega
    rw [List.length_filter_eq_length_iff] at heq
    obtain ⟨e, he, her⟩ := List.mem_map.mp hk_slice
    have h1 := heq e he
    rw [decide_eq_true_iff] at h1
    omega
  -- the next arity is the pruned length
  have har_succ : (pipeSeq nba hne htotal w (i + 1)).comp.arity
      = (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.length := by
    rw [pipeSeq_comp_succ]
    rw [msComponentTransition_arity_eq]
    simp only [pipeSpec, identityMergeStrategy, mergeSlice_identity]
  omega

/-- **The Regime from the DPA-acceptance witness** (the E0 → E2/E3 bridge):
    the smallest i.o.-green/finitely-red rank `k` of
    `exists_rank_witness`, taken at a GREEN time `i₀`, is a component rank
    (`green_lt_poolSize`), and it persists by the `arity_succ_gt_of`
    induction. -/
theorem regime_of_witness [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k : ℕ}
    (hgreen_io : ∃ᶠ n in atTop, (pipePrune nba hne htotal w n).domRank = k
      ∧ k ∈ (pipePrune nba hne htotal w n).green)
    (hno_ev : ∀ᶠ n in atTop, ∀ r, r ∈ (pipePrune nba hne htotal w n).green
      ∪ (pipePrune nba hne htotal w n).red → k ≤ r)
    (hred0 : k = 0 → ∀ n, k ∉ (pipePrune nba hne htotal w n).red)
    (hred_ev : 0 < k → ∀ᶠ n in atTop, k ∉ (pipePrune nba hne htotal w n).red) :
    ∃ i₀, Regime nba hne htotal w k i₀ := by
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hno_ev
  obtain ⟨N₄, hN₄⟩ : ∃ N, ∀ n ≥ N, k ∉ (pipePrune nba hne htotal w n).red := by
    by_cases hk0 : k = 0
    · exact ⟨0, fun n _ => hred0 hk0 n⟩
    · exact Filter.eventually_atTop.mp (hred_ev (Nat.pos_of_ne_zero hk0))
  have hfreq : ∃ᶠ n in atTop, ((pipePrune nba hne htotal w n).domRank = k
      ∧ k ∈ (pipePrune nba hne htotal w n).green) ∧ max (max N₂ N₄) 1 ≤ n :=
    hgreen_io.and_eventually (Filter.eventually_atTop.mpr ⟨max (max N₂ N₄) 1, fun n hn => hn⟩)
  obtain ⟨i₀, ⟨hdom0, hgreen0⟩, hi₀_ge⟩ := hfreq.exists
  have hi₀ : 1 ≤ i₀ := le_trans (Nat.le_max_right (max N₂ N₄) 1) hi₀_ge
  have hi₀N₂ : N₂ ≤ i₀ :=
    le_trans (le_trans (Nat.le_max_left N₂ N₄) (Nat.le_max_left _ _)) hi₀_ge
  have hi₀N₄ : N₄ ≤ i₀ :=
    le_trans (le_trans (Nat.le_max_right N₂ N₄) (Nat.le_max_left _ _)) hi₀_ge
  have hk_pool : k < (pipeSeq nba hne htotal w i₀).poolSize :=
    green_lt_poolSize nba ((pipeSeq nba hne htotal w i₀).comp) (w i₀)
      (by simpa only [pipePrune] using hgreen0)
  have hk_card : k < Fintype.card Q := by
    have hpar : (pipeSeq nba hne htotal w i₀).comp.arity
        = (pipeSeq nba hne htotal w i₀).poolSize := by
      simpa only [pipeSeq] using macroStateSeqσ_poolSize_eq_arity nba (identityMergeStrategy Q)
        (initialMacroState nba hne) w (htrans_of_total nba htotal w) i₀ hi₀
    have hle := Component.arity_le_card (pipeSeq nba hne htotal w i₀).comp
    omega
  have hlt0 : k < (pipeSeq nba hne htotal w i₀).comp.arity := by
    have hpar : (pipeSeq nba hne htotal w i₀).comp.arity
        = (pipeSeq nba hne htotal w i₀).poolSize := by
      simpa only [pipeSeq] using macroStateSeqσ_poolSize_eq_arity nba (identityMergeStrategy Q)
        (initialMacroState nba hne) w (htrans_of_total nba htotal w) i₀ hi₀
    omega
  have hlt : ∀ i ≥ i₀, k < (pipeSeq nba hne htotal w i).comp.arity := by
    intro i hi
    obtain ⟨d, rfl⟩ : ∃ d, i = i₀ + d := ⟨i - i₀, by omega⟩
    induction d with
    | zero => simpa using hlt0
    | succ d ih =>
      have hno : ∀ r, r < k → r ∉ (pipePrune nba hne htotal w (i₀ + d)).green
          ∪ (pipePrune nba hne htotal w (i₀ + d)).red := by
        intro r hr hmem
        have := hN₂ (i₀ + d) (by omega) r (by simpa only [pipePrune] using hmem)
        omega
      have hk_nred : k ∉ (pipePrune nba hne htotal w (i₀ + d)).red :=
        hN₄ (i₀ + d) (by omega)
      have hstep := arity_succ_gt_of nba hne htotal w (k := k) (i := i₀ + d) (by omega)
        (by simpa only [pipePrune] using hno) (by simpa only [pipePrune] using hk_nred)
        (ih (by omega))
      simpa only [Nat.add_succ] using hstep
  exact ⟨i₀,
    { hi₀ := hi₀
    , hlt := hlt
    , hk_card := hk_card
    , hno_small := fun i hi r hr hmem => by
        have := hN₂ i (by omega) r (by simpa only [pipePrune] using hmem)
        omega
    , hk_nred := fun i hi => hN₄ i (by omega)
    , hgreen := hgreen_io.mono (fun n hn => by simpa only [pipePrune] using hn.2) }⟩

/-- **`lem:dpa_to_nba`** (det:1916): every word accepted by the determinized
    DPA is accepted by the NBA. -/
theorem determinizeE_complete [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (hacc : ωAcceptor.Accepts (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)) w) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_rank_witness nba hne htotal w hacc
  obtain ⟨i₀, R⟩ := regime_of_witness nba hne htotal w h1 h2 h3 h4
  exact exists_accepting_run nba hne htotal w R

/-- **The determinization correctness (automaton level):** for a total NBA with
    nonempty start, the DPA `determinizeE` accepts exactly the NBA's words. -/
theorem determinizeE_accepts_iff [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) :
    ωAcceptor.Accepts (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)) w
      ↔ ωAcceptor.Accepts nba w :=
  ⟨determinizeE_complete nba hne htotal w, fun h => determinizeE_accepts nba htotal w h⟩

end LeanNbadet.Determinize.Completeness
