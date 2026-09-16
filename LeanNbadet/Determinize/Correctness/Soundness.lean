import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.MacroState
import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.Correctness.ProfileTheory
import LeanNbadet.Determinize.Correctness.RankTree
import LeanNbadet.Determinize.Correctness.Hpsi
import Mathlib.Data.List.TakeWhile

/-!
# Soundness: L(NBA) ⊆ L(DPA) (thesis det:1423–1537)

The soundness proof shows that every word accepted by the NBA is also accepted
by the constructed DPA. The argument tracks an accepting NBA run through the
macro-state levels and shows the DPA emits even priority infinitely often.

## Proof structure (4 steps, det:1448–1532)

1. **Profile monotonicity** (det:1454–1496): the rank-profile of the tracked
   run-state cannot get worse (increase) during a transition.
2. **Profile stabilization** (det:1498–1506): finitely many profiles → the
   k-cut eventually stabilizes at some rank k.
3. **Last rank ≥ k** (det:1508–1516): after stabilization, the last rank of
   the k-cut stays ≥ k (otherwise the accepting state would make it green).
4. **k never red** (det:1518–1532): after stabilization, rank k cannot be red
   (would force the k-cut to shrink).
5. **Conclusion**: k is green i.o., red only finitely → smallest i.o. priority
   is 2k (even) → DPA accepts.

## Key notions

- **Rank-profile** `rp(q)`: the sequence of ranks along the path from root to
  `q`'s position in the rank tree (det:1348–1355). E.g., for the rank tree
  `1→2→4`, the profile of the state at position with rank 4 is `[1, 2, 4]`.
- **k-cut** `cut_k(a)`: the prefix of profile `a` up to and including the first
   rank ≥ k (det:1397–1398). E.g., `cut_2([1,2,4]) = [1,2]`, `cut_5([1,2,4]) = [1,2,4]`.
- **Better-than** ordering `a ≺ b`: lexicographic with "longer is better on ties"
  (det:1357–1363). Corresponds to left-to-right position (lem:rp_idx).

## Plumbing guide (for thesis readers who know basic Lean)

This section maps each Lean definition/proof to its thesis counterpart,
explaining *why* the Lean proof is shaped the way it is.

### Data definitions (encoding the thesis's mathematical objects)

| Lean def        | Thesis notion           | Thesis ref     | Notes                       |
|-----------------|-------------------------|----------------|-----------------------------|
| `rankProfile`   | `rp(q)` — rank-profile  | det:1348–1355  | Walks `Component.parent`    |
| `kcut k p`      | `cut_k(a)` — k-cut      | det:1397–1398  | `takeWhile (· < k)` + first |
| `profileLT`     | `a ≺ b` — "better-than" | det:1357–1363  | lex on common prefix        |
| `profileLEk`    | `a ⪯_k b`              | det:1400–1401  | compares k-cuts             |
| `profileEqk`    | `a =_k b`              | det:1402–1403  | k-cuts equal                |
| `kcutLast`      | `mᵢ := max cᵢ`         | det:1443       | last element of k-cut       |

### Proof lemmas (the 4-step soundness argument)

**Step 2 — `profile_stabilizes`** ✅ PROVED (det:1498–1506).

*Thesis argument:* "Finitely many rank-profiles, and the sequence is
non-increasing under `⪰_k`, so it must eventually stabilize."

*Lean plumbing:* We can't say "finitely many" directly. Instead, we:
1. Encode each k-cut as a **natural number** (`profileRank`) via base-`(M+2)`
   padding + foldl. This is a *strict-order embedding*: `profileLT a b →
   rank a < rank b` (proven in `profileLT_rank`, the hardest piece).
2. Track `r i := profileRank (kcut k (profiles i))` — a non-increasing
   bounded ℕ-sequence.
3. Apply `aux_anti_bounded_stabilizes` — the standard fact that a
   non-increasing ℕ-sequence bounded below eventually stabilizes.
   Proved by recursion on `hi - lo` (the "room" for strict decreases).

*Key helper — `profileLT_rank`* ✅ PROVED. This is the lex-encoding fact:
"if `a <lex b` (in the thesis's ≺ order), then the base-B numeric encoding
of `a` is strictly smaller than that of `b`." Three sub-helpers:
  - `h_foldl_init`: base-B foldl factors out the initial accumulator
    (`L.foldl f init = init * B^|L| + L.foldl f 0`). Proved by list
    induction with `Nat.add_mul`, `Nat.mul_assoc`, `Nat.mul_comm`.
  - `h_lex_strict`: if the HEADS differ (`a₀ < b₀`), the encodings differ
    regardless of the tails (since `a₀ * B^n + enc(tail) < b₀ * B^n`).
  - `h_lex_mono`: full lex-monotonicity by `List.Lex` induction — three
    constructors `nil`/`rel`/`cons`, each handled in one case.
  - `h_lex_extend`: `List.Lex` on `take m` prefixes extends to full lists
    (by induction on `m`, using the definitional reduction of `List.take`).

**Step 1 — `profile_monotone`** ✅ PROVED (det:1454–1496). Within-component
version: position `j ≤ i` implies `profileLEk ki (rp j) (rp i)` via `rp_idx`
+ `profileLEk_of_profileLT`.

**Steps 3+4 — `step3_4_combined`** ✅ (det:1508–1532). Combined into a single
lemma because the thesis treats them as one intertwined argument. The proof
is by contradiction: assuming `position < k`, a left-child visit leads to
contradiction in two cases (right child non-empty → monotonicity violation;
right child empty → green rank `< k` → priority `< 2k` violation). The
singleton-profile structure (a sort-based rerank would flatten the tree) means profile
stability alone cannot detect the set change in case 2 — the contradiction
requires combining profile monotonicity with priority/green reasoning.
**FULLY PROVEN** — all cases closed via `consolidated_rank_tracking`,
`green_iff_in_slice_and_ranksAtEmpty`, and `hpos_ge_k`.

### Lean tactics used (quick reference for thesis readers)

- `omega`: solves linear arithmetic over ℕ/ℤ. Cannot handle multiplication
  of two variables (e.g., `a * b`) — for that, use explicit rewriting.
- `induction ... generalizing X`: induction where `X` is universally
  quantified in the IH (so the IH can be applied to different `X` values).
- `revert ... ; induction`: move hypotheses back into the goal before
  induction, so the IH includes them.
- `rw [lemma]`: rewrite using an equation/iff. Only rewrites the FIRST
  match; use `simp only [lemma]` for all matches.
- `List.Lex (· < ·)`: Lean's built-in lexicographic order on lists.
  Three constructors: `nil` ([] < nonempty), `rel` (head strict),
  `cons` (same head, recurse on tails).
- `termination_by hi - lo`: for recursive proofs, specifies the
  well-founded measure that decreases. Lean checks this automatically.
-/

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable


/-! ## Run-tracking infrastructure (det:1428–1433)

The soundness proof starts by fixing an accepting NBA run ρ = q₀q₁q₂… and
tracking it through the DPA's macro-state levels. This section defines the
run-tracking machinery that connects the NBA run to the macro-state pipeline.

**Key pieces (thesis det:1428–1433):**
1. The accepting run `ρ : ℕ → Q` (from `ωAcceptor.Accepts`).
2. The macro-state sequence `cᵢ : Component Q poolSize` (from initial state + transitions).
3. The run-containment invariant `qᵢ ∈ Q_{cᵢ}` (proven by induction).
4. The profile sequence `pᵢ = rankProfile cᵢ (idx qᵢ)` (derived from containment).
-/

/-- Extract the accepting run from `ωAcceptor.Accepts`.

    Thesis (det:1428): "Let ρ=q₀q₁… be an accepting run of A on w."

    cslib's `Accepts (Buchi) := ∃ ss, Run ∧ ∃ᶠ k in atTop, ss k ∈ accept`.
    We destructure this to get the run sequence `ρ`, its start condition, its
    transition condition, and the infinite-acceptance condition. -/
noncomputable def acceptingRun (nba : NA.Buchi Q Symbol)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    Cslib.ωSequence Q :=
  Classical.choose haccept

/-- The accepting run starts in the NBA's initial set. -/
lemma acceptingRun_start (nba : NA.Buchi Q Symbol)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    (acceptingRun nba w haccept) 0 ∈ nba.start := by
  have h := Classical.choose_spec haccept
  show (Classical.choose haccept) 0 ∈ nba.start
  exact h.1.start

/-- The accepting run satisfies the transition relation at each step. -/
lemma acceptingRun_trans (nba : NA.Buchi Q Symbol)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ∀ i, nba.Tr ((acceptingRun nba w haccept) i) (w i)
                    ((acceptingRun nba w haccept) (i + 1)) := by
  intro i
  have h := Classical.choose_spec haccept
  exact h.1.trans i

/-- The accepting run visits accepting states infinitely often. -/
lemma acceptingRun_inf_accept (nba : NA.Buchi Q Symbol)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ∃ᶠ k in Filter.atTop, (acceptingRun nba w haccept) k ∈ nba.accept := by
  have h := Classical.choose_spec haccept
  exact h.2
noncomputable def macroStateSeq (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ℕ → MacroStateAt Q
  | 0 => ms0
  | n + 1 =>
    let prev := macroStateSeq nba ms0 w htrans n
    -- the Muller–Schupp pipeline: the identity merge strategy (WP-M — the
    -- σ-general sequence migrates with the engine, M4/M5)
    macroTransitionMS nba prev (w n) (htrans n prev)

/-- `macroStateSeq (n+1)` is obtained from `macroStateSeq n` via
    `macroTransition`. -/
lemma macroStateSeq_succ (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) :
    macroStateSeq nba ms0 w htrans (n + 1) =
    macroTransitionMS nba (macroStateSeq nba ms0 w htrans n) (w n)
      (htrans n (macroStateSeq nba ms0 w htrans n)) := by
  simp only [macroStateSeq, macroTransitionMS]

/-! ## The σ-general construction sequence (WP-M M4.4) -/

/-- **The σ-general macro-state sequence (det:1429–1430):** the construction
    parametrized by a merge strategy — at each step the pipeline
    `step → prune → merge (σ) → normalize` produces the next macro-state.
    The identity strategy recovers the Muller–Schupp sequence
    `macroStateSeq` (WP-M M4: the engine migrates to this form). -/
noncomputable def macroStateSeqσ (nba : NA.Buchi Q Symbol)
    [Fintype Q] (σ : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ℕ → MacroStateAt Q
  | 0 => ms0
  | n + 1 =>
    let prev := macroStateSeqσ nba σ ms0 w htrans n
    macroTransition nba prev (w n) σ (htrans n prev)

/-- `macroStateSeqσ (n+1)` is obtained from `macroStateSeqσ n` via the
    σ-general `macroTransition`. -/
lemma macroStateSeqσ_succ (nba : NA.Buchi Q Symbol)
    [Fintype Q] (σ : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) :
    macroStateSeqσ nba σ ms0 w htrans (n + 1) =
    macroTransition nba (macroStateSeqσ nba σ ms0 w htrans n) (w n) σ
      (htrans n (macroStateSeqσ nba σ ms0 w htrans n)) := by
  simp only [macroStateSeqσ]

/-- **The rank pool equals the arity from step 1 on (σ-general):** for
    `i ≥ 1` the state is a `macroTransition` output whose pool is the
    transition slice's length. -/
lemma macroStateSeqσ_poolSize_eq_arity (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σ : MergeStrategy Q) (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi : 1 ≤ i) :
    (macroStateSeqσ nba σ ms0 w htrans i).comp.arity
      = (macroStateSeqσ nba σ ms0 w htrans i).poolSize := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [macroStateSeqσ_succ nba σ ms0 w htrans i']
  rfl

/-- **The rank pool is bounded by `|Q|` from step 1 on (σ-general):** the
    merge cannot grow the state space beyond the component bound. -/
lemma macroStateSeqσ_poolSize_le_card (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σ : MergeStrategy Q) (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi : 1 ≤ i) :
    (macroStateSeqσ nba σ ms0 w htrans i).poolSize ≤ Fintype.card Q := by
  have harity := macroStateSeqσ_poolSize_eq_arity nba σ ms0 w htrans i hi
  rw [← harity]
  exact Component.arity_le_card _

/-- **The rank pool equals the arity from step 1 on** (WP-D): for `i ≥ 1`
    the component is a `normalize`-output — `preSliceToComponent` of the
    normalized slice — whose rank pool and arity are both the slice length. -/
lemma macroStateSeq_poolSize_eq_arity (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi : 1 ≤ i) :
    (macroStateSeq nba ms0 w htrans i).comp.arity
      = (macroStateSeq nba ms0 w htrans i).poolSize := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [macroStateSeq_succ nba ms0 w htrans i']
  rfl

/-- **The rank pool is bounded by `|Q|` from step 1 on** (WP-D): for `i ≥ 1`
    the component is a `normalize`-output, so `poolSize = arity ≤ |Q|`
    (`Component.arity_le_card`). -/
lemma macroStateSeq_poolSize_le_card (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi : 1 ≤ i) :
    (macroStateSeq nba ms0 w htrans i).poolSize ≤ Fintype.card Q := by
  have harity := macroStateSeq_poolSize_eq_arity nba ms0 w htrans i hi
  rw [← harity]
  exact Component.arity_le_card _

/-- **Every rank value below the arity is achieved by a transition
    component** (k-never-red value-surjectivity): for `i ≥ 1`, `c_i` is a
    `macroTransition` component, whose rank equals the previous
    `normalize`'s dense ranks (`macroTransition_rank_eq_r`); by
    `normalize_rank_surjective` (distinctness from
    `normalize_rank_injective`-style counting — supplied by the pruned-slice
    rank distinctness), every value `v < arity` is some position's rank.
    For `i = 0` we take the value-surjectivity as a hypothesis on `ms0`
    (the basic construction's `poolSize = arity` bijection property). -/
lemma macroStateSeq_rank_surjective (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (h_inj0 : ∀ (a b : Fin ms0.comp.arity),
      a ≠ b → (ms0.comp.rank a : ℕ) ≠ (ms0.comp.rank b : ℕ))
    (hsurj0 : ∀ v : ℕ, v < ms0.comp.arity →
      ∃ j : Fin ms0.comp.arity, (ms0.comp.rank j : ℕ) = v)
    : ∀ (i : ℕ) (v : ℕ),
      0 < i → v < (macroStateSeq nba ms0 w htrans i).comp.arity →
      ∃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
        ((macroStateSeq nba ms0 w htrans i).comp.rank j : ℕ) = v := by
  intro i v hpos hlt
  induction i with
  | zero => exact absurd hpos (by omega)
  | succ i ih =>
    -- c_{i+1} = macroTransition applied to c_i's macro-state
    rw [macroStateSeq_succ nba ms0 w htrans i]
    set ms_i := macroStateSeq nba ms0 w htrans i with hms_i
    set ms_i1 := macroTransitionMS nba ms_i (w i) (htrans i ms_i) with hms_i1
    -- arity = normalize slice length
    have h_arity : ms_i1.comp.arity =
        (normalize (prune (step nba ms_i.comp (w i))).slice).length := by
      show (macroTransitionMS nba ms_i (w i) (htrans i ms_i)).comp.arity = _
      rfl
    -- the pruned slice's ranks are pairwise distinct
    have h_ps_nodup : (((step nba ms_i.comp (w i))).map (·.r)).Nodup :=
      step_ranks_nodup_gen nba ms_i.comp (w i)
    have h_pr_nodup : ((prune (step nba ms_i.comp (w i))).slice.map (·.r)).Nodup :=
      prune_ranks_nodup _ h_ps_nodup
    have h_dist : ∀ (a b : ℕ) (ha : a < (prune (step nba ms_i.comp (w i))).slice.length)
        (hb : b < (prune (step nba ms_i.comp (w i))).slice.length), a ≠ b →
        ((prune (step nba ms_i.comp (w i))).slice[a]'ha).r ≠
        ((prune (step nba ms_i.comp (w i))).slice[b]'hb).r := by
      intro a b ha hb hab hcon
      have hpw : ((prune (step nba ms_i.comp (w i))).slice.map (·.r)).Pairwise (· ≠ ·) :=
        h_pr_nodup
      have hmap_len : ((prune (step nba ms_i.comp (w i))).slice.map (·.r)).length =
          (prune (step nba ms_i.comp (w i))).slice.length := by simp
      have hget_a : ((prune (step nba ms_i.comp (w i))).slice.map (·.r))[a]'(by
          rw [hmap_len]; exact ha) =
          ((prune (step nba ms_i.comp (w i))).slice[a]'ha).r := by
        simp only [List.getElem_map]
      have hget_b : ((prune (step nba ms_i.comp (w i))).slice.map (·.r))[b]'(by
          rw [hmap_len]; exact hb) =
          ((prune (step nba ms_i.comp (w i))).slice[b]'hb).r := by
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
    -- apply normalize_rank_surjective to the pruned slice
    have hv_pr : v < (prune (step nba ms_i.comp (w i))).slice.length := by
      have h1 : v < (normalize (prune (step nba ms_i.comp (w i))).slice).length :=
        hlt.trans_eq h_arity
      rw [normalize_length] at h1
      exact h1
    obtain ⟨idx, hidx_len, hidx_r⟩ :=
      normalize_rank_surjective (prune (step nba ms_i.comp (w i))).slice h_dist v hv_pr
    -- convert the slice index to a component position
    have hidx_arity : idx < ms_i1.comp.arity := by
      rw [h_arity, normalize_length]
      exact hidx_len
    refine ⟨⟨idx, hidx_arity⟩, ?_⟩
    have hrank := macroTransitionMS_rank_eq_r nba ms_i (w i) (htrans i ms_i)
      ⟨idx, hidx_arity⟩
    -- hrank : (ms_i1.comp.rank ⟨idx⟩) = (normalize ...).slice.get ⟨idx, _⟩ |>.r
    -- the get form equals the getElem form; hidx_r closes it
    rw [hrank]
    exact hidx_r


/-! ## Run-containment invariant (det:1432–1433)

The key invariant: at each step `i`, the run's current state `ρᵢ` is in the
union of sets of the macro-state `cᵢ` (i.e., `ρᵢ ∈ Q_{cᵢ}`).

**Base case (det:1428):** `ρ₀ ∈ nba.start = Q₀ ⊆ Q_{c₀}`.

**Inductive step:** if `q ∈ Q_t` and `Tr(q, wᵢ, q')`, then `q' ∈ Q_{t'}`.
Proof: `q' ∈ setImage(Q_t, wᵢ) = ∪_j reducedSucc(S_j)` (by
`reducedSucc_union_eq_image`). So `q'` is in some `reducedSucc(S_k)`,
hence in a left/right child of position `k` in the step output.
After prune (keeps non-empty children), merge (identity), normalize
(reorders + reranks), `q'` is in some set of `c_{i+1}`.
-/

/-- Rank-value surjectivity for transition components (`i ≥ 1`, no `ms0`
    side conditions): the component's ranks are the previous step's dense
    ranks, and `normalize_rank_surjective` makes those exhaust `[0, arity)`. -/
lemma macroStateSeq_rank_surj_succ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi : 1 ≤ i) (v : ℕ)
    (hv : v < (macroStateSeq nba ms0 w htrans i).comp.arity) :
    ∃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
      ((macroStateSeq nba ms0 w htrans i).comp.rank j : ℕ) = v := by
  obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  subst hi'
  rw [macroStateSeq_succ nba ms0 w htrans i']
  rw [macroStateSeq_succ nba ms0 w htrans i'] at hv
  have hps_ne := prune_slice_rank_ne nba (macroStateSeq nba ms0 w htrans i').comp (w i')
  have haeq : (macroTransitionMS nba (macroStateSeq nba ms0 w htrans i')
      (w i') (htrans i' (macroStateSeq nba ms0 w htrans i'))).comp.arity
      = (normalize (prune (step nba (macroStateSeq nba ms0 w htrans i').comp
          (w i'))).slice).length := rfl
  have hv' : v < (prune (step nba (macroStateSeq nba ms0 w htrans i').comp
      (w i'))).slice.length := by
    rw [haeq, normalize_length] at hv; exact hv
  obtain ⟨idx, hidx, hr⟩ := normalize_rank_surjective
    (prune (step nba (macroStateSeq nba ms0 w htrans i').comp (w i'))).slice hps_ne v hv'
  have hidx'' : idx < (macroTransitionMS nba (macroStateSeq nba ms0 w htrans i')
      (w i') (htrans i' (macroStateSeq nba ms0 w htrans i'))).comp.arity := by
    rw [haeq, normalize_length]; exact hidx
  refine ⟨⟨idx, hidx''⟩, ?_⟩
  have hkey := macroTransitionMS_rank_eq_r nba (macroStateSeq nba ms0 w htrans i')
    (w i') (htrans i' (macroStateSeq nba ms0 w htrans i')) ⟨idx, hidx''⟩
  simp only [List.get_eq_getElem] at hkey
  rw [hkey]
  exact hr


/-- The run-containment invariant: `ρ_i ∈ Q_{c_i}` for all `i`.

    Thesis (det:1432–1433): "Let p₀, p₁, … be the sequence of rank-profiles
    such that pᵢ = rp(qᵢ) are the rank profiles of states along the run."

    The containment `qᵢ ∈ Q_{cᵢ}` is the precondition for defining `pᵢ`:
    the profile is the sequence of ranks along the path from root to the
    position of `qᵢ` in the macro-state `cᵢ`.

    *Proof:* by induction on `i`.
    - Base: `ρ₀ ∈ nba.start` (from `acceptingRun_start`), and `c₀` is
      initialized with `nba.start` as its only set, so `Q_{c₀} = nba.start`.
    - Step: `ρ_i ∈ Q_{c_i}` and `Tr(ρ_i, w_i, ρ_{i+1})` → `ρ_{i+1} ∈ Q_{c_{i+1}}`.
      Uses `reducedSucc_union_eq_image` to show `ρ_{i+1}` is in some
      child set after `step`, then prune/normalize preserve membership. -/
private lemma preSliceToComponent_normalize_Q_t_eq
    (ps : PreSlice Q) (hpos : 0 < (normalize ps).length)
    (hne : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).s.Nonempty)
    (hdj : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s) :
    (preSliceToComponent_normalize ps hpos hne hdj).Q_t =
      ⋃ e ∈ normalize ps, (e : PreEntry Q).s := by
  ext q
  simp only [Component.Q_t, Set.mem_iUnion]
  constructor
  · intro ⟨i, hi⟩
    exact ⟨(normalize ps).get i, List.get_mem (normalize ps) i, hi⟩
  · intro ⟨e, he_mem, hq⟩
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he_mem
    refine ⟨⟨i, hi⟩, ?_⟩
    subst hi_eq
    exact hq
/-- **The σ-general transition's `Q_t` is the union of the transition
    slice's sets** (the σ-general form of the identity bridge used by
    `run_containment`): the merge only groups sets (their union is kept by
    `mergeSlice_union`), so the successor component's tracked-state carrier
    is the merged-normalized slice's union. -/
lemma macroTransition_Q_t_eq (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length) :
    (macroTransition nba ms x σ hpos).comp.Q_t
      = ⋃ e ∈ transSliceM nba ms.comp x σ hpos, (e : PreEntry Q).s := by
  have hne : 0 < (prune (step nba ms.comp x)).slice.length := by
    have hlen := normalize_length (prune (step nba ms.comp x)).slice
    omega
  have h_prune : ∀ e ∈ (prune (step nba ms.comp x)).slice, e.s.Nonempty :=
    prune_keeps_nonempty (step nba ms.comp x)
  have h_mg : ∀ e ∈ mergeSlice (prune (step nba ms.comp x)).slice
      (σ.choose (prune (step nba ms.comp x)).slice (prune (step nba ms.comp x)).domRank
        (prune (step nba ms.comp x)).green hne), e.s.Nonempty :=
    mergeSlice_keeps_nonempty _ h_prune
  have h_norm : ∀ e ∈ normalize (mergeSlice (prune (step nba ms.comp x)).slice
      (σ.choose (prune (step nba ms.comp x)).slice (prune (step nba ms.comp x)).domRank
        (prune (step nba ms.comp x)).green hne)), e.s.Nonempty :=
    normalize_keeps_nonempty _ h_mg
  have h_key := preSliceToComponent_normalize_Q_t_eq
    (mergeSlice (prune (step nba ms.comp x)).slice
      (σ.choose (prune (step nba ms.comp x)).slice (prune (step nba ms.comp x)).domRank
        (prune (step nba ms.comp x)).green hne))
    (by rw [normalize_length, mergeSlice_length]; omega)
    (fun i => h_norm _ (List.get_mem _ i))
    (by
      intro i j hij
      have hpair : (mergeSlice (prune (step nba ms.comp x)).slice
          (σ.choose (prune (step nba ms.comp x)).slice (prune (step nba ms.comp x)).domRank
            (prune (step nba ms.comp x)).green hne)).Pairwise
          (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
        mergeSlice_pairwise_disjoint _
          (prune_slice_pairwise_disjoint (step nba ms.comp x)
            (step_pairwise_disjoint nba ms.comp x))
      have hnpair : (normalize (mergeSlice (prune (step nba ms.comp x)).slice
          (σ.choose (prune (step nba ms.comp x)).slice (prune (step nba ms.comp x)).domRank
            (prune (step nba ms.comp x)).green hne))).Pairwise
          (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
        normalize_preserves_pairwise_s _ hpair
      by_cases hlt : i < j
      · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hnpair i j hlt
      · have hji : j < i := by omega
        exact Disjoint.symm
          ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hnpair j i hji))
  exact h_key

theorem run_containment
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∀ i, (acceptingRun nba w haccept) i ∈
        (macroStateSeq nba ms0 w htrans i).comp.Q_t := by
  intro i
  induction i with
  | zero => exact hinit
  | succ i' ih =>
    let ρ := acceptingRun nba w haccept
    let c := macroStateSeq nba ms0 w htrans
    have h_tr := acceptingRun_trans nba w haccept i'
    have h_qt := ih
    have h_img : ρ (i' + 1) ∈ nba.setImage (c i').comp.Q_t (w i') := by
      rw [LTS.mem_setImage]
      exact ⟨ρ i', h_qt, h_tr⟩
    have h_eq : (⋃ j : Fin (c i').comp.arity, reducedSucc nba (c i').comp j (w i'))
              = nba.setImage (c i').comp.Q_t (w i') :=
      reducedSucc_union_eq_image nba (c i').comp (w i')
    rw [← h_eq] at h_img
    simp only [Set.mem_iUnion] at h_img
    obtain ⟨k, hk_reduced⟩ := h_img
    have h_step : ρ (i' + 1) ∈ ⋃ e ∈ step nba (c i').comp (w i'), (e : PreEntry Q).s := by
      have h := step_covers_reducedSucc nba (c i').comp (w i')
      have h_in_A : ρ (i' + 1) ∈
          ⋃ k : Fin (c i').comp.arity, reducedSucc nba (c i').comp k (w i') := by
        simp only [Set.mem_iUnion]
        exact ⟨k, hk_reduced⟩
      exact h h_in_A
    have h_prune : ρ (i' + 1) ∈
        ⋃ e ∈ (prune (step nba (c i').comp (w i'))).slice, (e : PreEntry Q).s :=
      prune_preserves_union (step nba (c i').comp (w i')) h_step
    have h_norm : ρ (i' + 1) ∈
        ⋃ e ∈ normalize (prune (step nba (c i').comp (w i'))).slice, (e : PreEntry Q).s :=
      normalize_preserves_union _ _ h_prune
    have h_succ : macroStateSeq nba ms0 w htrans (i' + 1) =
        macroTransitionMS nba (c i') (w i') (htrans i' (c i')) :=
      macroStateSeq_succ _ _ _ _ _
    rw [h_succ]
    have h_eq_Q_t : (macroTransitionMS nba (c i') (w i') (htrans i' (c i'))).comp.Q_t =
        ⋃ e ∈ normalize (prune (step nba (c i').comp (w i'))).slice,
          (e : PreEntry Q).s := by
      show (preSliceToComponent_normalize
        (prune (step nba (c i').comp (w i'))).slice _ _ _).Q_t =
        ⋃ e ∈ normalize (prune (step nba (c i').comp (w i'))).slice,
          (e : PreEntry Q).s
      rw [preSliceToComponent_normalize_Q_t_eq]
    rw [h_eq_Q_t]
    exact h_norm

/-- **The σ-general run containment:** the tracked accepting run stays in the
    tracked-state set `Q_t` along the σ-general construction — the merge
    only groups sets (their union is preserved by `mergeSlice_union`), so
    the identity-pipeline argument transports verbatim. -/
theorem run_containmentσ
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∀ i, (acceptingRun nba w haccept) i ∈
        (macroStateSeqσ nba σs ms0 w htrans i).comp.Q_t := by
  intro i
  induction i with
  | zero => exact hinit
  | succ i' ih =>
    let ρ := acceptingRun nba w haccept
    let cσ := macroStateSeqσ nba σs ms0 w htrans
    have h_tr := acceptingRun_trans nba w haccept i'
    have h_qt := ih
    have h_img : ρ (i' + 1) ∈ nba.setImage (cσ i').comp.Q_t (w i') := by
      rw [LTS.mem_setImage]
      exact ⟨ρ i', h_qt, h_tr⟩
    have h_eq : (⋃ j : Fin (cσ i').comp.arity, reducedSucc nba (cσ i').comp j (w i'))
              = nba.setImage (cσ i').comp.Q_t (w i') :=
      reducedSucc_union_eq_image nba (cσ i').comp (w i')
    rw [← h_eq] at h_img
    simp only [Set.mem_iUnion] at h_img
    obtain ⟨k, hk_reduced⟩ := h_img
    have h_step : ρ (i' + 1) ∈ ⋃ e ∈ step nba (cσ i').comp (w i'), (e : PreEntry Q).s := by
      have h := step_covers_reducedSucc nba (cσ i').comp (w i')
      have h_in_A : ρ (i' + 1) ∈
          ⋃ k : Fin (cσ i').comp.arity, reducedSucc nba (cσ i').comp k (w i') := by
        simp only [Set.mem_iUnion]
        exact ⟨k, hk_reduced⟩
      exact h h_in_A
    have h_prune : ρ (i' + 1) ∈
        ⋃ e ∈ (prune (step nba (cσ i').comp (w i'))).slice, (e : PreEntry Q).s :=
      prune_preserves_union (step nba (cσ i').comp (w i')) h_step
    have hne : 0 < (prune (step nba (cσ i').comp (w i'))).slice.length := by
      have hlen := normalize_length (prune (step nba (cσ i').comp (w i'))).slice
      have := htrans i' (cσ i')
      omega
    have h_mg : ρ (i' + 1) ∈ ⋃ e ∈ mergeSlice (prune (step nba (cσ i').comp (w i'))).slice
        (σs.choose (prune (step nba (cσ i').comp (w i'))).slice
          (prune (step nba (cσ i').comp (w i'))).domRank
          (prune (step nba (cσ i').comp (w i'))).green hne), (e : PreEntry Q).s :=
      mergeSlice_union _ _ h_prune
    have h_norm : ρ (i' + 1) ∈ ⋃ e ∈ normalize (mergeSlice
        (prune (step nba (cσ i').comp (w i'))).slice
        (σs.choose (prune (step nba (cσ i').comp (w i'))).slice
          (prune (step nba (cσ i').comp (w i'))).domRank
          (prune (step nba (cσ i').comp (w i'))).green hne)), (e : PreEntry Q).s :=
      normalize_preserves_union _ _ h_mg
    have h_succ : macroStateSeqσ nba σs ms0 w htrans (i' + 1) =
        macroTransition nba (cσ i') (w i') σs (htrans i' (cσ i')) :=
      macroStateSeqσ_succ _ _ _ _ _ _
    rw [h_succ]
    rw [macroTransition_Q_t_eq nba (cσ i') (w i') σs (htrans i' (cσ i'))]
    exact h_norm

/-- **Tree-model `profileAt` (R5):** the rank-profile of the tracked run-state
    at time `n` along the tree-preserving `macroStateSeq`. Uses `rankProfileOf`
    to extract the rank path from root to the tracked state. -/
noncomputable def profileAt
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) : List ℕ :=
  rankProfileOf (macroStateSeq nba ms0 w htrans n).comp
    (acceptingRun nba w haccept n)
    (run_containment nba w haccept ms0 hinit htrans n)

/-- **Tree-model `profileAtσ` (R5, σ-general):** the rank-profile of the
    tracked run-state at time `n` along the σ-general construction — the
    form the σ-general soundness theorem (WP-M M4.4) consumes. -/
noncomputable def profileAtσ
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σ : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (n : ℕ) : List ℕ :=
  rankProfileOf (macroStateSeqσ nba σ ms0 w htrans n).comp
    (acceptingRun nba w haccept n)
    (run_containmentσ nba σ w haccept ms0 hinit htrans n)

/-- **R9: Profile stabilization for `profileAt` (det:1498-1506).**
    Applies `profile_stabilizes` to the `profileAt` sequence, using `hmono`
    and `hbounded` as hypotheses. After some time `i0`, the k-cut is stable. -/
lemma profileAt_stabilizes
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k bound : ℕ)
    (hmono : ∀ i, profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (profileAt nba w haccept ms0 hinit htrans i))
    (hbounded : ∀ i, (kcut k (profileAt nba w haccept ms0 hinit htrans i)).length ≤ bound ∧
      ∀ r ∈ kcut k (profileAt nba w haccept ms0 hinit htrans i), r ≤ bound + k) :
    ∃ i₀, ∀ i ≥ i₀,
      profileEqk k (profileAt nba w haccept ms0 hinit htrans i)
                  (profileAt nba w haccept ms0 hinit htrans (i + 1)) := by
  exact profile_stabilizes
    (fun n => profileAt nba w haccept ms0 hinit htrans n) k bound hmono hbounded

/-- **hbounded is provable**: the k-cut of `profileAt n` has length ≤ `k + 1`
    (strictly increasing profile → at most k elements < k, plus 1 ≥ k, via
    `rankProfile_strictly_increasing` + `kcut_length_le_of_pairwise_lt`)
    and all elements ≤ `Fintype.card Q` (profile elements < poolSize = arity ≤ |Q|,
    via `rankProfile_elements_lt_poolSize` + `Component.arity_le_card`).
    The plumbing through `idxOf`/`rankProfileOf` is the same pattern as
    `step3_4_combined` (requires `Classical.choose` position tracking). -/
lemma profileAt_hbounded
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) :
    ∃ bound : ℕ, ∀ i, (kcut k (profileAt nba w haccept ms0 hinit htrans i)).length ≤ bound ∧
      ∀ r ∈ kcut k (profileAt nba w haccept ms0 hinit htrans i), r ≤ bound + k := by
  -- For n ≥ 1: poolSize = arity ≤ |Q| (macroTransition sets poolSize = slice.length = arity)
  -- For n = 0: poolSize = ms0.poolSize (might be larger, use as bound)
  -- Length: always ≤ k+1 (strictly increasing profile)
  set card := Fintype.card Q
  set bound := max (k + 1) (max ms0.poolSize card)
  refine ⟨bound, ?_⟩
  intro i
  let c := (macroStateSeq nba ms0 w htrans i).comp
  let pool := (macroStateSeq nba ms0 w htrans i).poolSize
  let ρ := acceptingRun nba w haccept
  have h_rc : ρ i ∈ c.Q_t := run_containment nba w haccept ms0 hinit htrans i
  have h_pos : ∃ pos : Fin c.arity, c.idxOf (ρ i) = some pos ∧ ρ i ∈ c.sets pos := by
    rw [Component.Q_t, Set.mem_iUnion] at h_rc
    obtain ⟨pos, hpos⟩ := h_rc
    refine ⟨pos, ?_, hpos⟩
    have h_ex : ∃ j : Fin c.arity, ρ i ∈ c.sets j := ⟨pos, hpos⟩
    have h_choose_eq : Classical.choose h_ex = pos := by
      apply c.idxOf_unique
      · exact Classical.choose_spec h_ex
      · exact hpos
    rw [Component.idxOf, dif_pos h_ex, h_choose_eq]
  obtain ⟨pos, h_idxOf, h_pos_mem⟩ := h_pos
  have h_profile : profileAt nba w haccept ms0 hinit htrans i = rankProfile c pos := by
    show rankProfileOf c (ρ i) h_rc = rankProfile c pos
    rw [rankProfileOf, h_idxOf]
  -- Element bound
  have h_elem : ∀ r ∈ kcut k (profileAt nba w haccept ms0 hinit htrans i), r ≤ bound + k := by
    intro r hr
    have h_mem : r ∈ rankProfile c pos := by
      rw [← h_profile]; exact kcut_elements_mem r hr
    have h_lt : r < pool := rankProfile_elements_lt_poolSize c pos r h_mem
    -- pool ≤ max ms0.poolSize card: for n=0, pool=ms0.poolSize; for n≥1, pool=arity≤card
    have h_pool_le : pool ≤ max ms0.poolSize card := by
      by_cases hi : i = 0
      · -- n = 0: pool = ms0.poolSize
        show (macroStateSeq nba ms0 w htrans i).poolSize ≤ max ms0.poolSize card
        rw [hi]
        show (macroStateSeq nba ms0 w htrans 0).poolSize ≤ max ms0.poolSize card
        rw [show macroStateSeq nba ms0 w htrans 0 = ms0 from rfl]
        omega
      · -- n ≥ 1: pool = arity ≤ card (from macroTransition construction)
        have : pool = c.arity := by
          obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
          subst hm
          have h_succ : macroStateSeq nba ms0 w htrans (m + 1) =
            macroTransitionMS nba (macroStateSeq nba ms0 w htrans m) (w m)
              (htrans m (macroStateSeq nba ms0 w htrans m)) := macroStateSeq_succ _ _ _ _ _
          show (macroStateSeq nba ms0 w htrans (m + 1)).poolSize =
               (macroStateSeq nba ms0 w htrans (m + 1)).comp.arity
          rw [h_succ]
          rfl
        rw [this]; exact c.arity_le_card.trans (Nat.le_max_right _ _)
    omega
  -- Length bound
  have h_pw := rankProfile_strictly_increasing c pos
  have h_len : (kcut k (profileAt nba w haccept ms0 hinit htrans i)).length ≤ bound := by
    rw [h_profile]; exact (kcut_length_le_of_pairwise_lt h_pw).trans (Nat.le_max_left _ _)
  exact ⟨h_len, h_elem⟩
lemma soundness_conclusion
    (priority : ℕ → ℕ)  -- priority sequence of the DPA run
    (k : ℕ)
    (hgreen_io : ∃ i₀, ∀ i ≥ i₀, priority i ≠ 2 * k → priority i > 2 * k)
    -- After i₀, no priority below 2k appears (no rank < k is active).
    (hgreen : ∀ j, ∃ i ≥ j, priority i = 2 * k) :
    -- Priority 2k appears i.o.
    -- Conclusion: the smallest i.o. priority is even (it's 2k).
    ∃ m, (∀ j, ∃ i ≥ j, priority i = m) ∧ Even m ∧
          ∀ m' < m, ∃ i₀, ∀ i ≥ i₀, priority i ≠ m' := by
  -- m = 2k is i.o. (by hgreen), even (trivially), and no smaller priority
  -- is i.o. (by hgreen_io: after some i₀, all priorities are either 2k or > 2k).
  obtain ⟨i₀, h_no_below⟩ := hgreen_io
  refine ⟨2 * k, hgreen, ⟨k, by omega⟩, ?_⟩
  -- Show: for all m' < 2k, m' is not i.o.
  intro m' hm'
  -- After i₀, priority ≠ m' (since m' < 2k, and after i₀ priority ≥ 2k).
  refine ⟨i₀, fun i hi => ?_⟩
  have h := h_no_below i hi
  by_contra heq
  -- heq : priority i = m'
  -- m' < 2k, so priority i < 2k
  have hne : priority i ≠ 2 * k := by omega
  -- h hne : priority i > 2 * k
  have := h hne
  omega

/-- **C1 (tree-model):** accepting run visits left children infinitely often.
    Same as `accepting_run_visits_leftChild_inf` but using `macroStateSeq` and
    `run_containment` (tree-preserving normalize). -/
lemma accepting_run_visits_leftChild_inf_tree
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∃ᶠ i in Filter.atTop,
      ∃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
        (acceptingRun nba w haccept) (i + 1) ∈
          leftChild nba (macroStateSeq nba ms0 w htrans i).comp j (w i) := by
  let ρ := acceptingRun nba w haccept
  let c := macroStateSeq nba ms0 w htrans
  have h_inf_accept := acceptingRun_inf_accept nba w haccept
  have h_inf_accept_succ : ∃ᶠ i in Filter.atTop, ρ (i + 1) ∈ nba.accept := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk_ge, hk_acc⟩ := (Filter.frequently_atTop.mp h_inf_accept) (N + 1)
    refine ⟨k - 1, ?_, ?_⟩
    · omega
    · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      rw [hk1]; exact hk_acc
  have h_rc := run_containment nba w haccept ms0 hinit htrans
  refine h_inf_accept_succ.mono ?_
  intro i hi_accept
  have h_tr := acceptingRun_trans nba w haccept i
  have h_img : ρ (i + 1) ∈ nba.setImage (c i).comp.Q_t (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rc i, h_tr⟩
  exact accepting_successor_in_some_leftChild nba (c i).comp (w i)
    (ρ (i + 1)) hi_accept h_img

/-- Helper for `step3_4_combined`: if `e_surv.r ≥ k` and `hfrozen` holds, then
    the run-state's position in `c_{j+1}` has rank `≥ k`, giving
    `kcutLast k (profileAt (j+1)) ≥ k`, contradicting constancy. -/
private lemma step3_4_r_ge_k_contradiction
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol) (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q) (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i₀ j : ℕ) (hj_i₀ : i₀ ≤ j) (i : ℕ) (hi_ge : i₀ ≤ i) (hij : i ≤ j)
    (hfrozen : ∀ i ≥ i₀, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice))
    (h_const : ∀ j' ≥ i,
      profileAt nba w haccept ms0 hinit htrans j' =
      profileAt nba w haccept ms0 hinit htrans i)
    (h_lt : kcutLast k (profileAt nba w haccept ms0 hinit htrans i) < k)
    (prune_j : PruneResult Q)
    (e_surv : PreEntry Q) (h_surv_mem : e_surv ∈ prune_j.slice)
    (h_rho_in_es : (acceptingRun nba w haccept) (j + 1) ∈ e_surv.s)
    (h_er_ge_k : k ≤ e_surv.r)
    (h_prune_eq : prune_j = prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))) :
    False := by
  subst h_prune_eq
  -- Now prune_j is replaced by prune (step ...) everywhere; types match by defeq
  obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp h_surv_mem
  have hidx_norm : idx < (normalize (prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice).length := by
    rw [normalize_length]; exact hidx_len
  have hfrozen_j : k ≤ ((prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice.filter (fun e => e.r < k)).length :=
    hfrozen j hj_i₀
  have h_er_ge_k' : k ≤ ((prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice[idx]'hidx_len).r := by
    rw [hidx_eq]; exact h_er_ge_k
  have h_dense_ge : k ≤ ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice)[idx]'hidx_norm).r :=
    normalize_dense_rank_ge_of_frozen _ k idx hidx_len h_er_ge_k' hfrozen_j
  -- After subst, (macroStateSeq (j+1)).comp.arity = (normalize (prune (step ...)).slice).length by defeq
  have h_rank_ge : k ≤ ((macroStateSeq nba ms0 w htrans (j + 1)).comp.rank
      ⟨idx, hidx_norm⟩ : ℕ) := by
    have h : ((macroStateSeq nba ms0 w htrans (j + 1)).comp.rank ⟨idx, hidx_norm⟩ : ℕ) =
        ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice).get
          ⟨idx, hidx_norm⟩).r := rfl
    rw [h, List.get_eq_getElem]; exact h_dense_ge
  have h_sets : (macroStateSeq nba ms0 w htrans (j + 1)).comp.sets
      ⟨idx, hidx_norm⟩ = e_surv.s := by
    have h1 : (macroStateSeq nba ms0 w htrans (j + 1)).comp.sets ⟨idx, hidx_norm⟩ =
        (List.get (normalize (prune (step nba (macroStateSeq nba ms0 w htrans j).comp (w j))).slice)
          ⟨idx, hidx_norm⟩).s := rfl
    rw [h1, List.get_eq_getElem]
    have h2 := normalize_get_s _ idx hidx_len
    rw [h2, hidx_eq]
  let ρ := acceptingRun nba w haccept
  have h_rc := run_containment nba w haccept ms0 hinit htrans (j + 1)
  have h_rho_in_sets : ρ (j + 1) ∈
      (macroStateSeq nba ms0 w htrans (j + 1)).comp.sets ⟨idx, hidx_norm⟩ := by
    rw [h_sets]; exact h_rho_in_es
  have h_idxOf : (macroStateSeq nba ms0 w htrans (j + 1)).comp.idxOf
      (ρ (j + 1)) = some ⟨idx, hidx_norm⟩ := by
    have h_ex : ∃ i, ρ (j + 1) ∈
        (macroStateSeq nba ms0 w htrans (j + 1)).comp.sets i :=
      ⟨⟨idx, hidx_norm⟩, h_rho_in_sets⟩
    have h_choose_eq : Classical.choose h_ex = ⟨idx, hidx_norm⟩ := by
      apply (macroStateSeq nba ms0 w htrans (j + 1)).comp.idxOf_unique
      · exact Classical.choose_spec h_ex
      · exact h_rho_in_sets
    rw [Component.idxOf, dif_pos h_ex, h_choose_eq]
  have h_profile : profileAt nba w haccept ms0 hinit htrans (j + 1) =
      rankProfile (macroStateSeq nba ms0 w htrans (j + 1)).comp ⟨idx, hidx_norm⟩ := by
    show rankProfileOf (macroStateSeq nba ms0 w htrans (j + 1)).comp
        (ρ (j + 1)) h_rc = _
    rw [rankProfileOf, h_idxOf]
  have h_kcutLast_ge : k ≤ kcutLast k (profileAt nba w haccept ms0 hinit htrans (j + 1)) := by
    rw [h_profile]
    exact rankProfile_kcutLast_ge_of_rank_ge ⟨idx, hidx_norm⟩ h_rank_ge
  have h_const_j1 := h_const (j + 1) (by omega : i ≤ j + 1)
  rw [h_const_j1] at h_kcutLast_ge
  exact absurd h_kcutLast_ge (Nat.not_le_of_lt h_lt)

/-- **Step 3+4 combined (tree-model): after stabilization, mᵢ ≥ k (det:1508–1532).**

    Tree-preserving version: uses `profileAt` (multi-element profiles) and
    `normalize` (order-preserving rerank). Takes `hmono` (step monotonicity)
    as a hypothesis.

    *Proof:* Assume `kcutLast k (profileAt i) < k`. By `kcut_eq_self_of_kcutLast_lt`
    + `profile_eq_of_profileEqk_of_kcutLast_lt` + stability: profile is constant.
    C1 gives a left-child visit at `j ≥ i`. The left child's fresh rank `≥ k`.
    After normalize (dense rank), the component's rank at the run-state's position
    is `≥ k` (from `normalize_dense_rank_ge_of_frozen` + `hfrozen`).
    By `rankProfile_kcutLast_ge_of_rank_ge`: `kcutLast k (profileAt (j+1)) ≥ k`,
    contradicting constancy. The `r < k` sub-cases use the green/domRank argument. -/
lemma step3_4_combined
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i₀ : ℕ)
    (hstable : ∀ i ≥ i₀,
      profileEqk k (profileAt nba w haccept ms0 hinit htrans i)
                  (profileAt nba w haccept ms0 hinit htrans (i + 1)))
    (hmono : ∀ i ≥ i₀,
      profileLEk k (profileAt nba w haccept ms0 hinit htrans (i + 1))
                   (profileAt nba w haccept ms0 hinit htrans i))
    (hi₀_pos : 1 ≤ i₀)
    (hdomrank_ge_k : ∀ i ≥ i₀,
      k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank)
    (hpool_ge_k : ∀ i ≥ i₀,
      k ≤ (macroStateSeq nba ms0 w htrans i).poolSize)
    (hfrozen : ∀ i ≥ i₀, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice)) :
    ∀ i ≥ i₀, k ≤ kcutLast k (profileAt nba w haccept ms0 hinit htrans i) := by
  -- C1: accepting run visits left children infinitely often.
  have h_c1 := accepting_run_visits_leftChild_inf_tree nba w haccept ms0 hinit htrans
  intro i hi_ge
  by_contra hcontra
  have h_lt : kcutLast k (profileAt nba w haccept ms0 hinit htrans i) < k := by omega
  -- Constancy: profileAt j = profileAt i for all j ≥ i
  -- (stability + kcutLast < k → profile_eq_of_profileEqk_of_kcutLast_lt)
  have h_const : ∀ j ≥ i,
      profileAt nba w haccept ms0 hinit htrans j =
      profileAt nba w haccept ms0 hinit htrans i := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'_i₀ : i₀ ≤ j' := Nat.le_trans hi_ge hj'
      have hstab := hstable j' hj'_i₀
      have h_lt_j' : kcutLast k (profileAt nba w haccept ms0 hinit htrans j') < k :=
        ih.symm ▸ h_lt
      have := profile_eq_of_profileEqk_of_kcutLast_lt hstab h_lt_j'
      rw [← this, ih]
  -- C1: get a left-child visit at j ≥ i
  have h_visits_inf : ∃ᶠ j in Filter.atTop, j ≥ i ∧
      ∃ m : Fin (macroStateSeq nba ms0 w htrans j).comp.arity,
        (acceptingRun nba w haccept) (j + 1) ∈
          leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j) := by
    have := h_c1
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j, hj_ge, hj_visit⟩ := (Filter.frequently_atTop.mp this) (max N i)
    exact ⟨j, by omega, (by omega : i ≤ j), hj_visit⟩
  obtain ⟨j, hj_ge_i, hj_ge_N, hj_visit⟩ :=
    (Filter.frequently_atTop.mp h_visits_inf) i
  obtain ⟨m, hm⟩ := hj_visit
  let step_j := step nba (macroStateSeq nba ms0 w htrans j).comp (w j)
  let prune_j := prune step_j
  have hj_i₀ : i₀ ≤ j := Nat.le_trans hi_ge hj_ge_i
  have h_leftChild_nonempty : (leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j)).Nonempty :=
    ⟨(acceptingRun nba w haccept) (j + 1), hm⟩
  have h_step_mem : ⟨leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j),
                     (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ)⟩ ∈ step_j :=
    leftChild_rank_is_fresh nba (macroStateSeq nba ms0 w htrans j).comp m (w j)
  have h_survives : ∃ e' ∈ prune_j.slice,
      e'.s = leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j) :=
    nonempty_entry_survives_prune step_j
      ⟨leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j),
       (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ)⟩
      h_step_mem h_leftChild_nonempty
  obtain ⟨e_surv, h_surv_mem, h_surv_s⟩ := h_survives
  have h_r_in_slice : e_surv.r ∈ prune_j.slice.map (·.r) := by
    simp only [List.mem_map, exists_prop]
    exact ⟨e_surv, h_surv_mem, rfl⟩
  have h_rho_in_es : (acceptingRun nba w haccept) (j + 1) ∈ e_surv.s := by
    rw [h_surv_s]; exact hm
  have h_tracking := consolidated_rank_tracking step_j e_surv.r h_r_in_slice
  rcases h_tracking with h_in_empty | h_from_nonempty
  · -- Case A: r ∈ ranksAtEmpty
    have h_green : e_surv.r ∈ prune_j.green :=
      (green_iff_in_slice_and_ranksAtEmpty step_j e_surv.r).mpr ⟨h_r_in_slice, h_in_empty⟩
    by_cases hrk : e_surv.r < k
    · -- r < k and green → domRank ≤ r < k, contradicting domRank ≥ k
      have hdom := domRank_le_of_green step_j e_surv.r h_green
      have hk := hdomrank_ge_k j hj_i₀
      have hk' : k ≤ (prune step_j).domRank := hk
      omega
    · -- r ≥ k: dense rank ≥ k → kcutLast ≥ k → contradiction with constancy
      exact step3_4_r_ge_k_contradiction nba w haccept ms0 hinit htrans k i₀ j hj_i₀ i hi_ge
        hj_ge_i hfrozen h_const h_lt prune_j e_surv h_surv_mem h_rho_in_es (by omega) rfl
  · -- Case B: ∃ non-empty entry with rank r
    by_cases hrk : e_surv.r < k
    · -- r < k: consolidated → ranksAtEmpty → green → domRank ≤ r < k → contradiction
      have hpool := hpool_ge_k j hj_i₀
      have h_lt_orig : e_surv.r ≠ (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ) := by omega
      have hunique : ∀ e' ∈ step_j,
          e'.s = leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j) →
          e'.r = (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ) := by
        intro e' he' hs'
        have h_mem : e' ∈ step nba (macroStateSeq nba ms0 w htrans j).comp (w j) := he'
        simp only [step, List.mem_flatMap] at h_mem
        obtain ⟨n, hn_mem, hn_in⟩ := h_mem
        have hn_val : n < (macroStateSeq nba ms0 w htrans j).comp.arity := List.mem_range.mp hn_mem
        rw [dif_pos hn_val] at hn_in
        simp only [List.mem_cons, List.mem_singleton] at hn_in
        rcases hn_in with heq1 | heq2
        · let n_fin : Fin (macroStateSeq nba ms0 w htrans j).comp.arity := ⟨n, hn_val⟩
          have hs_eq : leftChild nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j) =
              leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j) := by
            have : e'.s = _ := hs'; rw [heq1] at this; exact this
          by_cases hnm : (n : ℕ) = (m : ℕ)
          · have : e'.r = (macroStateSeq nba ms0 w htrans j).poolSize + n := by rw [heq1]
            omega
          · exfalso
            have hne : n_fin ≠ m := by
              intro h; apply hnm; have := Fin.val_inj.mpr h; exact this
            have h_disj : Disjoint
                (leftChild nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j))
                (leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j)) := by
              have hrs : Disjoint
                  (reducedSucc nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j))
                  (reducedSucc nba (macroStateSeq nba ms0 w htrans j).comp m (w j)) :=
                reducedSucc_disjoint nba (macroStateSeq nba ms0 w htrans j).comp n_fin m (w j) hne
              exact Set.disjoint_of_subset
                (@Set.inter_subset_left _ (reducedSucc nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j)) nba.accept)
                (@Set.inter_subset_left _ (reducedSucc nba (macroStateSeq nba ms0 w htrans j).comp m (w j)) nba.accept)
                hrs
            have h_nonempty : (leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j)).Nonempty :=
              h_leftChild_nonempty
            rw [← hs_eq] at h_nonempty
            exact absurd h_nonempty (by
              have h_inter : (leftChild nba (macroStateSeq nba ms0 w htrans j).comp n_fin (w j)) ∩
                     (leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j)) = ∅ :=
                Set.disjoint_iff_inter_eq_empty.mp h_disj
              rw [← hs_eq, Set.inter_self] at h_inter
              exact (Set.not_nonempty_iff_eq_empty.mpr h_inter))
        · rcases heq2 with heq2' | hempty
          · exfalso
            have h_rc_subset : e'.s ⊆ (nba.accept : Set Q)ᶜ := by
              rw [heq2']; intro q hq; exact hq.2
            have h_lc_subset : e'.s ⊆ (nba.accept : Set Q) := by
              rw [hs']; intro q hq; exact hq.2
            have h_ne : e'.s.Nonempty := by rw [hs']; exact h_leftChild_nonempty
            obtain ⟨q, hq⟩ := h_ne
            exact absurd (h_lc_subset hq) (h_rc_subset hq)
          · exact absurd hempty (by simp)
      have h_in_empty := consolidated_lt_original_in_ranksAtEmpty step_j
        ⟨leftChild nba (macroStateSeq nba ms0 w htrans j).comp m (w j),
         (macroStateSeq nba ms0 w htrans j).poolSize + (m : ℕ)⟩
        h_step_mem h_leftChild_nonempty hunique e_surv.r
        ⟨e_surv, h_surv_mem, h_surv_s, rfl⟩ h_lt_orig
      have h_green : e_surv.r ∈ prune_j.green :=
        (green_iff_in_slice_and_ranksAtEmpty step_j e_surv.r).mpr ⟨h_r_in_slice, h_in_empty⟩
      have hdom := domRank_le_of_green step_j e_surv.r h_green
      have hk := hdomrank_ge_k j hj_i₀
      have hk' : k ≤ (prune step_j).domRank := hk
      omega
    · -- r ≥ k: same dense rank argument
      exact step3_4_r_ge_k_contradiction nba w haccept ms0 hinit htrans k i₀ j hj_i₀ i hi_ge
        hj_ge_i hfrozen h_const h_lt prune_j e_surv h_surv_mem h_rho_in_es (by omega) rfl

/-! ## hmono: cross-step profile monotonicity (det:1454–1496) -/

/-- `kcut k (l ++ [x])` = `l ++ [x]` when `l` has no element `≥ k`
    (`l.dropWhile (· < k) = []`), and = `kcut k l` when `l` has an element
    `≥ k` (the cut is determined by `l` alone, since the `≥k` element already
    occurs in `l` and `takeWhile`/`dropWhile` stop there). -/
lemma kcut_append_singleton {k : ℕ} {l : List ℕ} {x : ℕ} :
    kcut k (l ++ [x]) = if l.dropWhile (· < k) = [] then l ++ [x] else kcut k l := by
  by_cases h_drop : l.dropWhile (· < k) = []
  · rw [if_pos h_drop]
    have h_all := List.dropWhile_eq_nil_iff.mp h_drop
    have h_take_l : l.takeWhile (· < k) = l := List.takeWhile_eq_self_iff.mpr h_all
    have h_take_app : (l ++ [x]).takeWhile (· < k) = l ++ [x].takeWhile (· < k) :=
      List.takeWhile_append_of_pos h_all
    have h_drop_app : (l ++ [x]).dropWhile (· < k) = [x].dropWhile (· < k) :=
      List.dropWhile_append_of_pos h_all
    show kcut k (l ++ [x]) = l ++ [x]
    unfold kcut
    rw [h_take_app, h_drop_app]
    by_cases hxk : decide (x < k) = true
    · have hxd : [x].dropWhile (· < k) = [] := by
        rw [List.dropWhile_cons, if_pos hxk, List.dropWhile_nil]
      have hxt : [x].takeWhile (· < k) = [x] := by
        rw [List.takeWhile_cons, if_pos hxk, List.takeWhile_nil]
      rw [hxd, hxt]; simp
    · have hxd : [x].dropWhile (· < k) = [x] := by
        rw [List.dropWhile_cons, if_neg hxk]
      have hxt : [x].takeWhile (· < k) = [] := by
        rw [List.takeWhile_cons, if_neg hxk]
      rw [hxd, hxt]; simp
  · rw [if_neg h_drop]
    have h_p_eq : l.takeWhile (· < k) ++ l.dropWhile (· < k) = l := by simp
    have h_tw_neg : ¬ (l.takeWhile (· < k)).length = l.length := by
      intro h
      have h_sum : (l.takeWhile (· < k)).length + (l.dropWhile (· < k)).length = l.length := by
        rw [← List.length_append, h_p_eq]
      rw [h] at h_sum
      have h_dw : (l.dropWhile (· < k)).length = 0 := by omega
      exact h_drop (List.length_eq_zero_iff.mp h_dw)
    have h_take_app : (l ++ [x]).takeWhile (· < k) = l.takeWhile (· < k) := by
      rw [List.takeWhile_append, if_neg h_tw_neg]
    have h_drop_app : (l ++ [x]).dropWhile (· < k) = l.dropWhile (· < k) ++ [x] := by
      rw [List.dropWhile_append]
      cases h : l.dropWhile (· < k) with
      | nil => exact absurd h h_drop
      | cons hd tl => simp [h]
    show kcut k (l ++ [x]) = kcut k l
    unfold kcut
    rw [h_take_app, h_drop_app]
    cases h : l.dropWhile (· < k) with
    | nil => exact absurd h h_drop
    | cons hd tl => simp [h]

lemma kcut_append_singleton_pos {k : ℕ} {l : List ℕ} {x : ℕ}
    (h : l.dropWhile (· < k) = []) : kcut k (l ++ [x]) = l ++ [x] := by
  rw [kcut_append_singleton, if_pos h]

lemma kcut_append_singleton_neg {k : ℕ} {l : List ℕ} {x : ℕ}
    (h : l.dropWhile (· < k) ≠ []) : kcut k (l ++ [x]) = kcut k l := by
  rw [kcut_append_singleton, if_neg h]

/-- `kcut k l = l` iff `l.dropWhile (· < k) = []` (all `< k`) or
    `l.dropWhile (· < k) = [h]` (a single `≥ k` element at the end). -/
lemma kcut_eq_self_iff {k : ℕ} {l : List ℕ} :
    kcut k l = l ↔
      l.dropWhile (· < k) = [] ∨
      ∃ h, l.dropWhile (· < k) = [h] := by
  constructor
  · intro heq
    by_cases h_drop : l.dropWhile (· < k) = []
    · exact Or.inl h_drop
    · right
      obtain ⟨hd, tl, h_drop_cons⟩ := List.exists_cons_of_ne_nil h_drop
      have h_split : l.takeWhile (· < k) ++ l.dropWhile (· < k) = l := by simp
      have h_kcut : kcut k l = l.takeWhile (· < k) ++ [hd] := by
        unfold kcut; rw [h_drop_cons]
      rw [h_drop_cons] at h_split
      rw [h_kcut] at heq
      -- heq: l.takeWhile (·<k) ++ [hd] = l; h_split: l.takeWhile (·<k) ++ hd :: tl = l
      have h_eq : l.takeWhile (· < k) ++ [hd] = l.takeWhile (· < k) ++ hd :: tl :=
        heq.trans h_split.symm
      have h_tl_nil : tl = [] := by
        have h_len : (l.takeWhile (· < k) ++ [hd]).length =
                     (l.takeWhile (· < k) ++ hd :: tl).length := by rw [h_eq]
        simp only [List.length_append, List.length_cons, List.length_nil] at h_len
        have : tl.length = 0 := by omega
        exact List.length_eq_zero_iff.mp this
      refine ⟨hd, ?_⟩
      rw [h_drop_cons, h_tl_nil]
  · rintro (h | ⟨h, hd_drop⟩)
    · -- all < k
      have h_all := List.dropWhile_eq_nil_iff.mp h
      have h_take : l.takeWhile (· < k) = l := List.takeWhile_eq_self_iff.mpr h_all
      unfold kcut; rw [h, h_take]; simp
    · unfold kcut; rw [hd_drop]
      have h_split : l.takeWhile (· < k) ++ l.dropWhile (· < k) = l := by simp
      rw [hd_drop] at h_split
      exact h_split

/-- If `l.dropWhile (· < k) = h :: _` then `¬ (h < k)` (head of dropWhile
    fails the predicate). -/
lemma dropWhile_head_ge {k : ℕ} {l : List ℕ} {h : ℕ} {tl : List ℕ}
    (h_drop : l.dropWhile (· < k) = h :: tl) : ¬ (h < k) :=
  head_dropWhile_not_lt h_drop

lemma profileLT_snoc_of_ascending (A B : List ℕ) (an bo : ℕ)
    (hLT : profileLT A B)
    (hA : ∀ a ∈ A, a ≤ an) (hB : ∀ b ∈ B, b ≤ bo) (hle : an ≤ bo) :
    profileLT (A ++ [an]) (B ++ [bo]) := by
  -- m' = min (A.length+1) (B.length+1) = min A.length B.length + 1
  have h_m_eq : min (A ++ [an]).length (B ++ [bo]).length = min A.length B.length + 1 := by
    simp only [List.length_append, List.length_singleton, Nat.add_min_add_right]
  have h_take_A_full : (A ++ [an]).take (A.length + 1) = A ++ [an] :=
    List.take_of_length_le (by simp [List.length_append])
  have h_take_B_full : (B ++ [bo]).take (B.length + 1) = B ++ [bo] :=
    List.take_of_length_le (by simp [List.length_append])
  -- Helper: take (i+1) l = take i l ++ [l.get ⟨i, h⟩] (when i < l.length)
  have h_take_A_len : A.take A.length = A := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
  have h_take_B_len : B.take B.length = B := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
  unfold profileLT at hLT
  rcases Nat.lt_trichotomy A.length B.length with hlt | heq_len | hgt
  · -- A.length < B.length: m = A.length, profileLT A B must be lex (A.take A.length = A < B.take A.length)
    rw [min_eq_left (Nat.le_of_lt hlt)] at hLT
    rcases hLT with hlex | ⟨heq, hgt2⟩
    · -- hlex : A < B.take A.length (lex)
      unfold profileLT
      rw [h_m_eq, min_eq_left (by omega)]
      left
      rw [h_take_A_full]
      have h_take_B : (B ++ [bo]).take (A.length + 1) = B.take (A.length + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      rw [h_take_B]
      -- B.take (A.length+1) = B.take A.length ++ [B.get ⟨A.length, hlt⟩]
      have h_B_split : B.take (A.length + 1) = B.take A.length ++ [B[A.length]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      rw [h_B_split]
      have hlex_lex : List.Lex (· < ·) A (B.take A.length) := by
        have : A.take A.length < B.take A.length := hlex
        rw [h_take_A_len] at this; exact (List.lt_iff_lex_lt _ _).mp this
      have hlen_eq : A.length = (B.take A.length).length := by simp [List.length_take, min_eq_left (Nat.le_of_lt hlt)]
      -- B[A.length] = B.get ⟨A.length, hlt⟩; use the [] form consistently
      have h_B_get : B[A.length] = B.get ⟨A.length, hlt⟩ := rfl
      rw [h_B_get]
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_both hlex_lex hlen_eq _ _)
    · exfalso; omega
  · -- A.length = B.length: m = A.length, profileLT A B must be lex (A < B)
    rw [heq_len, min_self] at hLT
    rcases hLT with hlex | ⟨heq, hgt2⟩
    · unfold profileLT
      rw [h_m_eq, ← heq_len, min_self]
      left
      rw [h_take_A_full]
      have h_take_B_eq : (B ++ [bo]).take (A.length + 1) = B ++ [bo] := by
        rw [heq_len]; exact h_take_B_full
      rw [h_take_B_eq]
      have hlex_lex : List.Lex (· < ·) A B := by
        have hlex' : A < B := by
          have hAA : A.take B.length = A := by rw [← heq_len]; exact h_take_A_len
          have hBB : B.take B.length = B := h_take_B_len
          have := hlex; rw [hAA, hBB] at this; exact this
        exact (List.lt_iff_lex_lt _ _).mp hlex'
      have hlen_eq : A.length = B.length := heq_len
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_both hlex_lex hlen_eq _ _)
    · exfalso; omega
  · -- A.length > B.length: m = B.length, profileLT A B: lex OR equal-prefix+longer
    rw [min_eq_right (Nat.le_of_lt hgt)] at hLT
    rcases hLT with hlex | ⟨heq, hgt2⟩
    · -- hlex : A.take B.length < B (lex)
      unfold profileLT
      rw [h_m_eq, min_eq_right (by omega)]
      left
      have h_take_A : (A ++ [an]).take (B.length + 1) = A.take (B.length + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      have h_A_split : A.take (B.length + 1) = A.take B.length ++ [A[B.length]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hgt, Option.toList_some]
      rw [h_take_A, h_A_split, h_take_B_full]
      have hlex_lex : List.Lex (· < ·) (A.take B.length) B := by
        have : A.take B.length < B.take B.length := hlex
        rw [h_take_B_len] at this; exact (List.lt_iff_lex_lt _ _).mp this
      have hlen_eq : (A.take B.length).length = B.length := by
        rw [List.length_take, min_eq_left (Nat.le_of_lt hgt)]
      have h_A_get : A[B.length] = A.get ⟨B.length, hgt⟩ := rfl
      rw [h_A_get]
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_both hlex_lex hlen_eq _ _)
    · -- heq : A.take B.length = B, hgt2 : A.length > B.length
      -- (A++[an]).take (B.length+1) = A.take B.length ++ [A.get B.length] = B ++ [A.get B.length]
      -- (B++[bo]).take (B.length+1) = B ++ [bo]
      -- A.get B.length ∈ A, so ≤ an ≤ bo.
      have h_A_get : A[B.length] ≤ bo := by
        have h_mem : A.get ⟨B.length, hgt⟩ ∈ A := A.get_mem ⟨B.length, hgt⟩
        have h_le_an : A.get ⟨B.length, hgt⟩ ≤ an := hA _ h_mem
        have h_eq : A[B.length] = A.get ⟨B.length, hgt⟩ := rfl
        rw [h_eq]; omega
      unfold profileLT
      rw [h_m_eq, min_eq_right (Nat.le_of_lt hgt)]
      show List.take (B.length + 1) (A ++ [an]) < List.take (B.length + 1) (B ++ [bo]) ∨
           (List.take (B.length + 1) (A ++ [an]) = List.take (B.length + 1) (B ++ [bo]) ∧
            (A ++ [an]).length > (B ++ [bo]).length)
      have h_take_A : (A ++ [an]).take (B.length + 1) = A.take (B.length + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      have h_A_split : A.take (B.length + 1) = A.take B.length ++ [A[B.length]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hgt, Option.toList_some]
      rw [h_take_A, h_A_split, heq, h_take_B_len, h_take_B_full]
      have h_A_get_eq : A[B.length] = A.get ⟨B.length, hgt⟩ := rfl
      rw [h_A_get_eq]
      have h_A_get_le : A.get ⟨B.length, hgt⟩ ≤ bo := by rw [← h_A_get_eq]; exact h_A_get
      rcases Nat.lt_or_eq_of_le h_A_get_le with hlt_ab | heq_ab
      · left
        exact (List.lt_iff_lex_lt _ _).mpr (lex_append_last B hlt_ab)
      · right
        constructor
        · rw [heq_ab]
        · simp only [List.length_append, List.length_singleton]; omega

lemma profileLT_append_right_of_lex {A B : List ℕ} (h : profileLT A B)
    (hlex : ∃ t < min A.length B.length, A.take (t+1) < B.take (t+1)) :
    profileLT A (B ++ [bo]) := by
  obtain ⟨t, ht_min, ht_lex⟩ := hlex
  have ht_A : t < A.length := ht_min.trans_le (Nat.min_le_left _ _)
  have ht_B : t < B.length := ht_min.trans_le (Nat.min_le_right _ _)
  have h_take_B_bo : (B ++ [bo]).take (t + 1) = B.take (t + 1) :=
    List.take_append_of_le_length (by omega)
  have hlex_lex : List.Lex (· < ·) (A.take (t + 1)) ((B ++ [bo]).take (t + 1)) := by
    rw [h_take_B_bo]; exact (List.lt_iff_lex_lt _ _).mp ht_lex
  have hlen_eq : (A.take (t + 1)).length = ((B ++ [bo]).take (t + 1)).length := by
    rw [h_take_B_bo]
    simp only [List.length_take]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  have h_A_split : A = A.take (t + 1) ++ A.drop (t + 1) := (List.take_append_drop _ _).symm
  have h_B_split : B ++ [bo] = (B ++ [bo]).take (t + 1) ++ (B ++ [bo]).drop (t + 1) :=
    (List.take_append_drop _ _).symm
  -- profileLT A (B++[bo]): lex case. The lex-decrease is at t < t+1 ≤ min A.length (B++[bo]).length.
  unfold profileLT
  left
  have h_m_le : t + 1 ≤ min A.length (B ++ [bo]).length := by
    simp only [List.length_append, List.length_singleton]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  let m := min A.length (B ++ [bo]).length
  have h_take_m_A : A.take m =
      A.take (t + 1) ++ (A.drop (t + 1)).take (m - (t + 1)) := by
    have h_tw_len : (A.take (t + 1)).length = t + 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    conv_lhs => rw [h_A_split]
    rw [List.take_append, h_tw_len, (List.take_eq_self_iff _).mpr (by rw [h_tw_len]; exact h_m_le)]
  have h_take_m_B : (B ++ [bo]).take m =
      (B ++ [bo]).take (t + 1) ++ ((B ++ [bo]).drop (t + 1)).take (m - (t + 1)) := by
    have h_tw_len : ((B ++ [bo]).take (t + 1)).length = t + 1 := by
      rw [List.length_take, List.length_append, List.length_singleton, Nat.min_eq_left (by omega)]
    conv_lhs => rw [h_B_split]
    rw [List.take_append, h_tw_len, (List.take_eq_self_iff _).mpr (by rw [h_tw_len]; exact h_m_le)]
  rw [h_take_m_A, h_take_m_B]
  exact (List.lt_iff_lex_lt _ _).mpr
    (List.Lex.append_both hlex_lex hlen_eq _ _)

/-- If `List.Lex (· < ·) (a.take m) (b.take m)` with `m ≤ a.length, b.length`,
    then there exists `t < m` with `a.take (t+1) < b.take (t+1)`. -/
private lemma lex_take_exists_pos {a b : List ℕ} {m : ℕ}
    (hm : m ≤ a.length) (hm' : m ≤ b.length)
    (hlex : List.Lex (· < ·) (a.take m) (b.take m)) :
    ∃ t < m, a.take (t + 1) < b.take (t + 1) := by
  induction m generalizing a b with
  | zero => exact absurd hlex (by simp [List.Lex])
  | succ n ih =>
    have h_a_pos : 0 < a.length := by omega
    have h_b_pos : 0 < b.length := by omega
    obtain ⟨hd_a, tl_a, rfl⟩ : ∃ hd tl, a = hd :: tl := by
      match a with
      | [] => simp at h_a_pos
      | h :: t => exact ⟨h, t, rfl⟩
    obtain ⟨hd_b, tl_b, rfl⟩ : ∃ hd tl, b = hd :: tl := by
      match b with
      | [] => simp at h_b_pos
      | h :: t => exact ⟨h, t, rfl⟩
    -- After subst, hm : n + 1 ≤ (hd_a :: tl_a).length, etc.
    have h_take_a : (hd_a :: tl_a).take (n + 1) = hd_a :: tl_a.take n := List.take_succ_cons
    have h_take_b : (hd_b :: tl_b).take (n + 1) = hd_b :: tl_b.take n := List.take_succ_cons
    rw [h_take_a, h_take_b] at hlex
    by_cases h_head : hd_a < hd_b
    · refine ⟨0, by omega, ?_⟩
      have ha1 : (hd_a :: tl_a).take 1 = [hd_a] := by rw [List.take_succ_cons, List.take_zero]
      have hb1 : (hd_b :: tl_b).take 1 = [hd_b] := by rw [List.take_succ_cons, List.take_zero]
      rw [ha1, hb1]
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel h_head)
    · have h_tl_a_len : n ≤ tl_a.length := by
        have h_len : (hd_a :: tl_a).length = tl_a.length + 1 := by simp
        omega
      have h_tl_b_len : n ≤ tl_b.length := by
        have h_len : (hd_b :: tl_b).length = tl_b.length + 1 := by simp
        omega
      cases hlex with
      | rel hrel => exact absurd hrel h_head
      | cons htail =>
        obtain ⟨t, ht, htlex⟩ := ih h_tl_a_len h_tl_b_len htail
        refine ⟨t + 1, by omega, ?_⟩
        have ha2 : (hd_a :: tl_a).take (t + 1 + 1) = hd_a :: tl_a.take (t + 1) :=
          List.take_succ_cons
        have hb2 : (hd_a :: tl_b).take (t + 1 + 1) = hd_a :: tl_b.take (t + 1) :=
          List.take_succ_cons
        rw [Nat.add_assoc, ha2, hb2]
        exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp htlex))

/-- **Snoc-ascending profileLEk:** if `profileLEk k A B`, all elements of `A`
    are `≤ an`, all elements of `B` are `≤ bo`, and `an ≤ bo`, then
    `profileLEk k (A ++ [an]) (B ++ [bo])`. -/
lemma profileLEk_snoc_of_ascending (k : ℕ) (A B : List ℕ) (an bo : ℕ)
    (hAB : profileLEk k A B)
    (hA : ∀ a ∈ A, a ≤ an) (hB : ∀ b ∈ B, b ≤ bo) (hle : an ≤ bo) :
    profileLEk k (A ++ [an]) (B ++ [bo]) := by
  unfold profileLEk at hAB
  show profileLT (kcut k (A ++ [an])) (kcut k (B ++ [bo])) ∨
       kcut k (A ++ [an]) = kcut k (B ++ [bo])
  by_cases hA_drop : A.dropWhile (· < k) = []
  · rw [kcut_append_singleton_pos hA_drop]
    by_cases hB_drop : B.dropWhile (· < k) = []
    · rw [kcut_append_singleton_pos hB_drop]
      rw [show kcut k A = A from (kcut_eq_self_iff.mpr (Or.inl hA_drop))] at hAB
      rw [show kcut k B = B from (kcut_eq_self_iff.mpr (Or.inl hB_drop))] at hAB
      rcases hAB with hLT | hEQ
      · left; exact profileLT_snoc_of_ascending A B an bo hLT hA hB hle
      · by_cases heq_ab : an = bo
        · right; rw [heq_ab]; exact congrArg (· ++ [bo]) hEQ
        · left
          have hlt_ab : an < bo := by omega
          rw [← hEQ]
          exact profileLT_append_last hlt_ab
    · rw [kcut_append_singleton_neg hB_drop]
      rw [show kcut k A = A from (kcut_eq_self_iff.mpr (Or.inl hA_drop))] at hAB
      rcases hAB with hLT | hEQ
      · left; exact profileLT_append_left (suffix := [an]) hLT
      · exfalso
        -- A = kcut k B. A has all < k; kcut k B has element ≥ k (head of B.dropWhile).
        have h_all_A : ∀ a ∈ A, a < k := by
          intro a ha
          have h_take : A.takeWhile (· < k) = A := List.takeWhile_eq_self_iff.mpr
            (List.dropWhile_eq_nil_iff.mp hA_drop)
          have := List.takeWhile_eq_self_iff.mp h_take a ha
          exact decide_eq_true_iff.mp this
        obtain ⟨hB, hB_rest, hB_drop_cons⟩ : ∃ hB hB_rest, B.dropWhile (· < k) = hB :: hB_rest := by
          rcases List.exists_cons_of_ne_nil hB_drop with ⟨hd, tl, h_eq⟩
          exact ⟨hd, tl, h_eq⟩
        have h_kB_has_ge : ∃ b ∈ kcut k B, k ≤ b := by
          have hkcut_B : kcut k B = B.takeWhile (· < k) ++ [hB] := by
            unfold kcut; rw [hB_drop_cons]
          refine ⟨hB, ?_, ?_⟩
          · rw [hkcut_B]; exact List.mem_append_right _ (List.mem_cons_self)
          · have : ¬ (hB < k) := dropWhile_head_ge hB_drop_cons
            omega
        obtain ⟨b, hb_mem, hb_ge⟩ := h_kB_has_ge
        exact absurd (h_all_A b (by rw [hEQ]; exact hb_mem)) (by omega)
  · rw [kcut_append_singleton_neg hA_drop]
    by_cases hB_drop : B.dropWhile (· < k) = []
    · rw [kcut_append_singleton_pos hB_drop]
      rw [show kcut k B = B from (kcut_eq_self_iff.mpr (Or.inl hB_drop))] at hAB
      have h_B_all_lt : ∀ b ∈ B, b < k := by
        intro b hb
        have h_take : B.takeWhile (· < k) = B := List.takeWhile_eq_self_iff.mpr
          (List.dropWhile_eq_nil_iff.mp hB_drop)
        have := List.takeWhile_eq_self_iff.mp h_take b hb
        exact decide_eq_true_iff.mp this
      obtain ⟨hA_hd, hA_rest, hA_drop_cons⟩ : ∃ hA hA_rest, A.dropWhile (· < k) = hA :: hA_rest := by
        rcases List.exists_cons_of_ne_nil hA_drop with ⟨hd, tl, h_eq⟩
        exact ⟨hd, tl, h_eq⟩
      have hkcut_A : kcut k A = A.takeWhile (· < k) ++ [hA_hd] := by
        unfold kcut; rw [hA_drop_cons]
      have h_kA_has_ge : ∃ a ∈ kcut k A, k ≤ a := by
        refine ⟨hA_hd, ?_, ?_⟩
        · rw [hkcut_A]; exact List.mem_append_right _ (List.mem_cons_self)
        · have : ¬ (hA_hd < k) := dropWhile_head_ge hA_drop_cons
          omega
      -- Every element of kcut k A is ≤ bo (kcut = A.takeWhile ++ [hA_hd], all from A, ≤ an ≤ bo).
      have h_kA_all_le_bo : ∀ x ∈ kcut k A, x ≤ bo := by
        intro x hx
        rw [hkcut_A] at hx
        rcases List.mem_append.mp hx with h_tw | h_last
        · -- x ∈ A.takeWhile (· < k) ⊆ A
          have h_in_A : x ∈ A := by
            have h_split : A.takeWhile (· < k) ++ A.dropWhile (· < k) = A := by simp
            rw [← h_split]; exact List.mem_append_left _ h_tw
          exact Nat.le_trans (hA x h_in_A) hle
        · -- x = hA_hd, hA_hd ∈ A
          simp only [List.mem_singleton] at h_last
          have h_in_A : hA_hd ∈ A := by
            have h_split : A.takeWhile (· < k) ++ A.dropWhile (· < k) = A := by simp
            rw [← h_split, hA_drop_cons]; exact List.mem_append_right _ (List.mem_cons_self)
          rw [h_last]
          exact Nat.le_trans (hA hA_hd h_in_A) hle
      rcases hAB with hLT | hEQ
      · -- hLT : profileLT (kcut k A) B. Two sub-cases: lex or equal-prefix+longer.
        unfold profileLT at hLT
        rcases hLT with hlex | ⟨heq, hgtr⟩
        · -- lex: extract t, use profileLT_append_right_of_lex.
          left
          have hlex' : ∃ t < min (kcut k A).length B.length,
              (kcut k A).take (t + 1) < B.take (t + 1) := by
            have hlex_lex : List.Lex (· < ·) ((kcut k A).take (min (kcut k A).length B.length))
                (B.take (min (kcut k A).length B.length)) :=
              (List.lt_iff_lex_lt _ _).mp hlex
            exact lex_take_exists_pos (Nat.min_le_left _ _) (Nat.min_le_right _ _) hlex_lex
          exact profileLT_append_right_of_lex (Or.inl hlex) hlex'
        · -- equal-prefix+longer: (kcut k A).take |B| = B, |kcut k A| > |B|.
          -- kcut k A = tw ++ [hA_hd], |tw| + 1 > |B| → |B| ≤ |tw|.
          -- B = tw.take |B|. kcutA[|B|] ≤ bo (all kcutA elements ≤ bo).
          -- |kcutA| ≥ |B|+1, so m' = |B|+1. Compare B ++ [kcutA[|B|]] vs B ++ [bo].
          set tw := A.takeWhile (· < k)
          have h_kA_len : (kcut k A).length = tw.length + 1 := by
            rw [hkcut_A]; simp [List.length_append, List.length_singleton]
          -- |B| ≤ |tw| (from hgtr : |kcutA| > |B| = |tw|+1 > |B|)
          have h_B_le_tw : B.length ≤ tw.length := by omega
          -- Convert heq to the clean form: (kcut k A).take B.length = B.
          -- heq : take (min |kcutA| |B|) kcutA = take (min |kcutA| |B|) B.
          -- min |kcutA| |B| = |B| (since |kcutA| > |B|). take |B| B = B.
          have h_heq_clean : (kcut k A).take B.length = B := by
            have h_min : min (kcut k A).length B.length = B.length := min_eq_right (Nat.le_of_lt hgtr)
            rw [h_min] at heq
            have h_take_B : B.take B.length = B := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
            rw [h_take_B] at heq; exact heq
          -- B = tw.take |B|
          have h_B_eq : B = tw.take B.length := by
            rw [hkcut_A] at h_heq_clean
            have h_take_split : (tw ++ [hA_hd]).take B.length = tw.take B.length := by
              rw [List.take_append_of_le_length h_B_le_tw]
            rw [h_take_split] at h_heq_clean; exact h_heq_clean.symm
          -- |B| < |kcutA| (from hgtr)
          have h_B_lt_kA : B.length < (kcut k A).length := hgtr
          -- kcutA[|B|] ≤ bo
          have h_kA_get_le_bo : (kcut k A).get ⟨B.length, h_B_lt_kA⟩ ≤ bo := by
            apply h_kA_all_le_bo
            exact List.get_mem _ _
          -- |kcutA| ≥ |B|+1
          have h_kA_ge : (kcut k A).length ≥ B.length + 1 := by omega
          -- m' = |B|+1
          have h_m' : min (kcut k A).length (B ++ [bo]).length = B.length + 1 := by
            simp only [List.length_append, List.length_singleton]
            exact min_eq_right h_kA_ge
          -- (B++[bo]).take (|B|+1) = B ++ [bo]
          have h_take_B_bo : (B ++ [bo]).take (B.length + 1) = B ++ [bo] :=
            List.take_of_length_le (by simp [List.length_append, List.length_singleton])
          -- kcutA.take (|B|+1) = B ++ [kcutA[|B|]]
          have h_take_kA : (kcut k A).take (B.length + 1) = B ++ [(kcut k A).get ⟨B.length, h_B_lt_kA⟩] := by
            have h1 : (kcut k A).take (B.length + 1) =
                (kcut k A).take B.length ++ [(kcut k A).get ⟨B.length, h_B_lt_kA⟩] := by
              rw [List.take_add_one, List.getElem?_eq_getElem h_B_lt_kA, Option.toList_some]
              rfl
            rw [h1, h_heq_clean]
          -- Now compare B ++ [kcutA[|B|]] vs B ++ [bo].
          by_cases h_cmp : (kcut k A).get ⟨B.length, h_B_lt_kA⟩ < bo
          · left
            unfold profileLT
            rw [h_m']
            show List.take (B.length + 1) (kcut k A) < List.take (B.length + 1) (B ++ [bo]) ∨
                 (List.take (B.length + 1) (kcut k A) = List.take (B.length + 1) (B ++ [bo]) ∧
                  (kcut k A).length > (B ++ [bo]).length)
            rw [h_take_kA, h_take_B_bo]
            left
            exact (List.lt_iff_lex_lt _ _).mpr (lex_append_last B h_cmp)
          · have h_cmp_eq : (kcut k A).get ⟨B.length, h_B_lt_kA⟩ = bo := by omega
            by_cases h_kA_longer : (kcut k A).length > B.length + 1
            · left
              unfold profileLT
              rw [h_m']
              show List.take (B.length + 1) (kcut k A) < List.take (B.length + 1) (B ++ [bo]) ∨
                   (List.take (B.length + 1) (kcut k A) = List.take (B.length + 1) (B ++ [bo]) ∧
                    (kcut k A).length > (B ++ [bo]).length)
              rw [h_take_kA, h_take_B_bo, h_cmp_eq]
              right
              constructor
              · rfl
              · simp only [List.length_append, List.length_singleton]; exact h_kA_longer
            · right
              have h_kA_eq : (kcut k A).length = B.length + 1 := by omega
              have h_take_all : (kcut k A).take (kcut k A).length = kcut k A :=
                (List.take_eq_self_iff _).mpr (Nat.le_refl _)
              -- kcut k A = kcutA.take (|kcutA|) = kcutA.take (|B|+1) = B ++ [kcutA[|B|]] = B ++ [bo]
              show kcut k A = B ++ [bo]
              rw [← h_take_all, h_kA_eq, h_take_kA, h_cmp_eq]
      · exfalso
        obtain ⟨a, ha_mem, ha_ge⟩ := h_kA_has_ge
        exact absurd (h_B_all_lt a (by rw [← hEQ]; exact ha_mem)) (by omega)
    · rw [kcut_append_singleton_neg hB_drop]
      exact hAB


/-! ## hmono: cross-step profile monotonicity (det:1454–1496)

**Step monotonicity (hmono core, det:1468–1477):** The profile of ρ(i+1) in
c_{i+1} is `profileLEk k` the rankProfile of position `p` in c_i, where p
is the position whose child contains ρ(i+1).

This is the pipeline correspondence: step → prune → normalize preserves
the k-cut structure because:
- With `hfrozen`: all entries with rank < k survive prune (at most k exist,
  at least k survive → all survive).
- `normalize` preserves rank ordering (`normalize_rank_lt_iff`).
- Right children have ranks < poolSize, left children ≥ poolSize, so left
  children can't be parents of right children → parent chain among right
  children is self-contained and mirrors c_i's.
- Dense ranks ≤ original ranks (`normalize_dense_rank_le`) → pointwise ≤.
- Left children's dense rank ≥ k (`normalize_dense_rank_ge_of_frozen`).

**This is the hardest part of hmono** — it requires proving the rank-tree
path correspondence between the step output and c_i. The proof outline:
- Right-child case: k-cut in c_{i+1} has same length as c_i's k-cut
  (boundary preserved by hfrozen), each element ≤ (dense ≤ original) →
  `profileLEk_of_pointwise_le`.
- Left-child case: k-cut in c_{i+1} is either same length and pointwise ≤
  (if some ancestor has rank ≥ k), or extended by a rank ≥ k (if all
  ancestors have rank < k) → `profileLEk_append_ge` or
  `profileLEk_of_pointwise_le`.
- In both cases, `profileLEk_trans` with `profile_monotone` (p ≤ pos_i)
  gives the final result. -/
/-- **WP-2 death lemma (slot form):** if the pruned-slice entry at slot `i` has
    pruned rank `< k`, then the transition component's position `i` has rank
    `< k` (dense rank ≤ pruned rank, by rank distinctness of the pruned slice),
    hence `kcutLast k` of its rank profile is `< k`
    (`rankProfile_kcutLast_lt_of_rank_lt`).  Kills the "α̃* < k" branch of the
    k-never-red argument: combined with `step3_4_combined` (`kcutLast ≥ k`
    after stabilization) the run state's survivor always has pruned rank ≥ k. -/
lemma kcutLast_lt_of_survivor_rank_lt (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length)
    (k : ℕ)
    (i : Fin (normalize (prune (step nba ms.comp x)).slice).length)
    (hr_lt : ((prune (step nba ms.comp x)).slice[i.val]'(by
      exact Nat.lt_of_lt_of_eq i.isLt
        (normalize_length (prune (step nba ms.comp x)).slice))).r < k) :
    kcutLast k (rankProfile (hpsiComponent nba ms.comp x hpos)
      (⟨i.val, i.isLt⟩ :
        Fin (hpsiComponent nba ms.comp x hpos).arity)) < k := by
  let pr := prune (step nba ms.comp x)
  have hlen : i.val < pr.slice.length :=
    Nat.lt_of_lt_of_eq i.isLt (normalize_length pr.slice)
  -- Rank distinctness of the pruned slice (hmono_step's h_inj pattern).
  have hps_nodup : (((step nba ms.comp x)).map (·.r)).Nodup :=
    step_ranks_nodup_gen nba ms.comp x
  have hpr_nodup : ((pr.slice).map (·.r)).Nodup := prune_ranks_nodup _ hps_nodup
  have h_inj : ∀ (a b : ℕ) (ha : a < pr.slice.length) (hb : b < pr.slice.length),
      a ≠ b → (pr.slice[a]'ha).r ≠ (pr.slice[b]'hb).r := by
    intro a b ha hb hab hcon
    have hpw : (pr.slice.map (·.r)).Pairwise (· ≠ ·) := hpr_nodup
    have hmap_len : (pr.slice.map (·.r)).length = pr.slice.length := by simp
    have hget_a : (pr.slice.map (·.r))[a]'(by rw [hmap_len]; exact ha)
        = (pr.slice[a]'ha).r := by
      simp only [List.getElem_map]
    have hget_b : (pr.slice.map (·.r))[b]'(by rw [hmap_len]; exact hb)
        = (pr.slice[b]'hb).r := by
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
  -- Dense rank at slot i.val is ≤ the pruned rank.
  have hdense : ((normalize pr.slice)[i.val]'(by
      exact Nat.lt_of_lt_of_eq hlen (normalize_length pr.slice).symm)).r
      ≤ (pr.slice[i.val]'hlen).r :=
    normalize_dense_rank_le pr.slice i.val hlen h_inj
  -- The transition component's rank at position i.val equals the dense rank.
  have hrank : ((hpsiComponent nba ms.comp x hpos).rank
      (⟨i.val, i.isLt⟩ : Fin (hpsiComponent nba ms.comp x hpos).arity) : ℕ)
      = ((normalize pr.slice)[i.val]'(by
          exact Nat.lt_of_lt_of_eq hlen (normalize_length pr.slice).symm)).r := by
    have har : i.val < (macroTransitionMS nba ms x hpos).comp.arity := by
      show i.val < List.length (normalize (prune (step nba ms.comp x)).slice)
      exact Nat.lt_of_lt_of_eq hlen (normalize_length pr.slice).symm
    have hmt := macroTransitionMS_rank_eq_r nba ms x hpos
      (⟨i.val, har⟩ :
        Fin (macroTransitionMS nba ms x hpos).comp.arity)
    rw [List.get_eq_getElem] at hmt
    exact hmt
  -- Combine: component rank < k, then the k-cut engine.
  have hrank_lt : ((hpsiComponent nba ms.comp x hpos).rank
      (⟨i.val, i.isLt⟩ : Fin (hpsiComponent nba ms.comp x hpos).arity) : ℕ) < k := by
    rw [hrank]
    exact lt_of_le_of_lt hdense hr_lt
  exact rankProfile_kcutLast_lt_of_rank_lt _ hrank_lt

/-- **WP-2, the rank-`k` step entry is empty (det:1523–1525):** under
    `domRank = k` with `k` red, a nonempty rank-`k` step entry would survive
    the prune with rank `= k` — contradicting `k ∈ red` (red ranks are absent
    from the pruned slice) — or with a consolidated rank `< k`, which is green
    (it lies in `ranksAtEmpty` and the pruned slice), forcing `domRank < k`. -/
lemma rank_k_step_entry_empty (nba : NA.Buchi Q Symbol) [Fintype Q]
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (k : ℕ)
    (hdom_eq : (prune (step nba c x)).domRank = k)
    (hk_red : k ∈ (prune (step nba c x)).red) :
    ∀ e ∈ step nba c x, e.r = k → ¬ e.s.Nonempty := by
  intro e he hrk hne
  -- A nonempty entry survives the prune with rank ≤ its own.
  obtain ⟨e', he'mem, he's, he'r_le⟩ :=
    nonempty_entry_survives_prune_rank_le (step nba c x) e he hne
  have hle : e'.r ≤ k := he'r_le.trans hrk.le
  have h_r_map : e'.r ∈ (prune (step nba c x)).slice.map (·.r) :=
    List.mem_map.mpr ⟨e', he'mem, rfl⟩
  by_cases hr_eq : e'.r = k
  · -- k survives → contradicts k ∈ red (red ranks are absent from the slice)
    rw [hr_eq] at h_r_map
    obtain ⟨_, h2⟩ := (red_iff (step nba c x) k).mp hk_red
    exact h2 h_r_map
  · -- Consolidated rank < k: green, forcing domRank < k
    have hlt : e'.r < k := by omega
    have h_uniq : ∀ e'' ∈ step nba c x, e''.s = e.s → e''.r = e.r := fun e'' he'' hs'' =>
      step_rank_eq_of_set_eq nba c x e e'' he he'' hs'' hne
    have h_rae : e'.r ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty (step nba c x) e he hne h_uniq e'.r
        ⟨e', he'mem, he's, rfl⟩ (fun h => hr_eq (h.trans hrk))
    have h_green : e'.r ∈ (prune (step nba c x)).green :=
      (green_iff_in_slice_and_ranksAtEmpty (step nba c x) e'.r).mpr ⟨h_r_map, h_rae⟩
    have h_dom_le := domRank_le_of_green (step nba c x) e'.r h_green
    rw [hdom_eq] at h_dom_le
    omega

/-- **WP-2, k is red (or the A = ∅ edge):** from `domRank = k` and
    `k ∉ green`, either `k ∈ red`, or the active-rank list `A = G ++ R` is
    empty (which forces `k = 2|Q|+1`, the `minD` default — the degenerate
    edge case handled separately). -/
lemma red_or_A_empty_of_domRank_eq (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (k : ℕ)
    (hdom : (prune ps).domRank = k) (hng : k ∉ (prune ps).green) :
    k ∈ (prune ps).red ∨
      ((prune ps).green = ∅ ∧ (prune ps).red = ∅ ∧
        k = 2 * Fintype.card Q + 1) := by
  simp only [prune, Set.mem_setOf_eq] at hdom ⊢
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set imgAlphaTilde := w.sliceRev.reverse.map (·.r) with himg
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde) with hR
  by_cases hA : G ++ R = []
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.eq_empty_iff_forall_notMem]
      intro n hn
      exact absurd (List.mem_append.mpr (Or.inl hn) : n ∈ G ++ R) (by rw [hA]; simp)
    · rw [Set.eq_empty_iff_forall_notMem]
      intro n hn
      exact absurd (List.mem_append.mpr (Or.inr hn) : n ∈ G ++ R) (by rw [hA]; simp)
    · have h1 : List.minD (2 * Fintype.card Q + 1) (G ++ R)
          = 2 * Fintype.card Q + 1 := by rw [hA]; rfl
      omega
  · left
    obtain ⟨a, as, hAcons⟩ := List.exists_cons_of_ne_nil hA
    rw [hAcons] at hdom
    have hkA : k ∈ a :: as := by
      rw [← hdom]
      exact List.minD_mem as
    rw [← hAcons] at hkA
    rcases List.mem_append.mp hkA with hg | hr
    · exact absurd hg hng
    · exact hr

/-- **Survivor rank dichotomy (k-red regime):** under `domRank = k`, a
    nonempty step entry's survivor either keeps the entry's own rank, or has
    rank `≥ k` (a lowered rank is consolidated from an empty set's rank, hence
    lies in `ranksAtEmpty` and the pruned slice — green — hence ≥
    `domRank = k`).  Feeds both the death branch and the live case of the
    k-never-red argument. -/
lemma survivor_rank_eq_or_ge (nba : NA.Buchi Q Symbol) [Fintype Q]
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (k : ℕ)
    (hdom_eq : (prune (step nba c x)).domRank = k)
    (e : PreEntry Q) (he : e ∈ step nba c x) (hne : e.s.Nonempty)
    (e' : PreEntry Q) (he'mem : e' ∈ (prune (step nba c x)).slice)
    (hs : e'.s = e.s) :
    e'.r = e.r ∨ k ≤ e'.r := by
  by_cases h : e'.r = e.r
  · exact Or.inl h
  · right
    have h_uniq : ∀ e'' ∈ step nba c x, e''.s = e.s → e''.r = e.r := fun e'' he'' hs'' =>
      step_rank_eq_of_set_eq nba c x e e'' he he'' hs'' hne
    have h_rae : e'.r ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty (step nba c x) e he hne h_uniq e'.r
        ⟨e', he'mem, hs, rfl⟩ h
    have h_r_map : e'.r ∈ (prune (step nba c x)).slice.map (·.r) :=
      List.mem_map.mpr ⟨e', he'mem, rfl⟩
    have h_green : e'.r ∈ (prune (step nba c x)).green :=
      (green_iff_in_slice_and_ranksAtEmpty (step nba c x) e'.r).mpr ⟨h_r_map, h_rae⟩
    have h_dom_le := domRank_le_of_green (step nba c x) e'.r h_green
    rw [hdom_eq] at h_dom_le
    exact h_dom_le

/-- **The ψ-exactness counting lemma** (k-never-red endgame engine): for a
    position `j` with old rank `< k`, its RC entry survives the prune with
    pruned rank EXACTLY the old rank `r = c.rank j` (consolidation only
    lowers toward absorbed ≥ k ranks — `survivor_rank_eq_or_ge` — and
    absorbed ranks are ≥ k because empty entries carry rank ≥ k
    (`nonempty_of_rank_lt_domRank`)). -/
lemma psi_survivor_rank_exact {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (hdom_eq : (prune (step nba c x)).domRank = k)
    (j : Fin c.arity) (hjk : (c.rank j : ℕ) < k) :
    ∃ s : Fin (prune (step nba c x)).slice.length,
      ((prune (step nba c x)).slice.get s).s = rightChild nba c j x ∧
      ((prune (step nba c x)).slice.get s).r = (c.rank j : ℕ) := by
  obtain ⟨idx, hidx, hs, hle⟩ := rc_survives_position nba c x k j
    (by rw [hdom_eq]) hjk
  refine ⟨⟨idx, hidx⟩, hs, ?_⟩
  -- the slice slot as an entry + membership in the pruned slice
  set e' := (prune (step nba c x)).slice.get ⟨idx, hidx⟩ with he'_def
  have he'_mem : e' ∈ (prune (step nba c x)).slice := by
    rw [he'_def]
    exact List.getElem_mem hidx
  -- e' survives the RC entry: same set, nonempty (the RC entry is nonempty
  -- since its rank < k = domRank)
  have h_rc_ne : (rightChild nba c j x).Nonempty := by
    have h_mem : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) ∈
        step nba c x := rightChild_rank_is_original nba c j x
    have h_lt : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q).r
        < (prune (step nba c x)).domRank := by
      show (c.rank j : ℕ) < _
      omega
    exact nonempty_of_rank_lt_domRank (step nba c x)
      (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) h_mem h_lt
  have hdom : k ≤ (prune (step nba c x)).domRank := by rw [hdom_eq]
  -- dichotomy: e'.r = own rank OR ≥ k; combined with ≤ own rank < k → =
  have h_dich := survivor_rank_eq_or_ge nba c x k hdom_eq
    (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q)
    (rightChild_rank_is_original nba c j x) h_rc_ne
    e' he'_mem hs
  have h_lt_own : (c.rank j : ℕ) < k := hjk
  rcases h_dich with h_eq | h_ge
  · exact h_eq
  · omega

/-- **Run-state successor entry (hmono_step Steps 1–3, extracted for the
    k-never-red argument):** the run's state ρ(i+1) lies in the step entry at
    the reducedSucc position `p ≤ pos_i` — i.e. in the left child (accepting
    successors) or the right child (non-accepting) of `p`'s set. -/
lemma run_succ_in_step_entry (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) :
    ∃ pos_i p : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
      (macroStateSeq nba ms0 w htrans i).comp.idxOf
          (acceptingRun nba w haccept i) = some pos_i ∧
      acceptingRun nba w haccept i
        ∈ (macroStateSeq nba ms0 w htrans i).comp.sets pos_i ∧
      (p : ℕ) ≤ (pos_i : ℕ) ∧
      (acceptingRun nba w haccept (i + 1)
          ∈ leftChild nba (macroStateSeq nba ms0 w htrans i).comp p (w i)
        ∨ acceptingRun nba w haccept (i + 1)
          ∈ rightChild nba (macroStateSeq nba ms0 w htrans i).comp p (w i)) := by
  have h_rc_i := run_containment nba w haccept ms0 hinit htrans i
  have h_tr := acceptingRun_trans nba w haccept i
  -- Step 1: ρ(i) is at position pos_i in c_i.
  have h_pos_i : ∃ pos_i : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
      (macroStateSeq nba ms0 w htrans i).comp.idxOf
          (acceptingRun nba w haccept i) = some pos_i ∧
      acceptingRun nba w haccept i
        ∈ (macroStateSeq nba ms0 w htrans i).comp.sets pos_i := by
    rw [Component.Q_t, Set.mem_iUnion] at h_rc_i
    obtain ⟨pos_i, hpos_i⟩ := h_rc_i
    refine ⟨pos_i, ?_, hpos_i⟩
    have h : ∃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
        acceptingRun nba w haccept i
          ∈ (macroStateSeq nba ms0 w htrans i).comp.sets j := ⟨pos_i, hpos_i⟩
    show (if h : ∃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
          acceptingRun nba w haccept i
            ∈ (macroStateSeq nba ms0 w htrans i).comp.sets j
          then some (Classical.choose h) else none) = some pos_i
    rw [dif_pos h]
    apply congrArg
    exact (macroStateSeq nba ms0 w htrans i).comp.idxOf_unique
      (Classical.choose_spec h) hpos_i
  obtain ⟨pos_i, hidx_i, h_rho_in_pos_i⟩ := h_pos_i
  -- Step 2: ρ(i+1) ∈ setImage(sets pos_i, w i).
  have h_img_pos : acceptingRun nba w haccept (i + 1)
      ∈ nba.setImage ((macroStateSeq nba ms0 w htrans i).comp.sets pos_i) (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨acceptingRun nba w haccept i, h_rho_in_pos_i, h_tr⟩
  -- Step 3: ρ(i+1) ∈ reducedSucc(c_i, p, w i) for some p ≤ pos_i.
  have h_img_qt : acceptingRun nba w haccept (i + 1)
      ∈ nba.setImage (macroStateSeq nba ms0 w htrans i).comp.Q_t (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨acceptingRun nba w haccept i, h_rc_i, h_tr⟩
  have h_eq_union : (⋃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
      reducedSucc nba (macroStateSeq nba ms0 w htrans i).comp j (w i))
      = nba.setImage (macroStateSeq nba ms0 w htrans i).comp.Q_t (w i) :=
    reducedSucc_union_eq_image nba (macroStateSeq nba ms0 w htrans i).comp (w i)
  rw [← h_eq_union] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos_i : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_i : ℕ) < p := by omega
    have h_subset : (macroStateSeq nba ms0 w htrans i).comp.sets pos_i
        ⊆ leftUnion (macroStateSeq nba ms0 w htrans i).comp p := by
      intro q hq
      simp only [leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_i, hp_gt⟩, hq⟩
    have h_img_subset : nba.setImage
        ((macroStateSeq nba ms0 w htrans i).comp.sets pos_i) (w i)
        ⊆ nba.setImage (leftUnion (macroStateSeq nba ms0 w htrans i).comp p) (w i) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    have h_in_left : acceptingRun nba w haccept (i + 1)
        ∈ nba.setImage (leftUnion (macroStateSeq nba ms0 w htrans i).comp p) (w i) :=
      h_img_subset h_img_pos
    rw [reducedSucc] at hp_reduced
    exact absurd h_in_left hp_reduced.2
  -- Step 4: reducedSucc = leftChild ∪ rightChild.
  have h_union := reducedSucc_eq_leftChild_union_rightChild nba
    (macroStateSeq nba ms0 w htrans i).comp p (w i)
  refine ⟨pos_i, p, hidx_i, h_rho_in_pos_i, hp_le, ?_⟩
  rw [h_union] at hp_reduced
  rcases hp_reduced with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **D1 prelude (extracted from the hmono_step preamble — thesis
    det:1466–1477's case-split input):** the run's position bridge across one
    transition.  `pos_i` is the position of `ρ i` in the current component
    (via `idxOf`), and `p ≤ pos_i` is a position whose restricted successor
    set contains `ρ (i+1)` (in fact the minimal one; the `p ≤ pos_i` bound
    comes from `S_{pos_i} ⊆ leftUnion p` for `pos_i < p`).  Uses NO rank or
    room hypotheses. -/
lemma run_transition_position (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) :
    ∃ (pos_i p : Fin (macroStateSeq nba ms0 w htrans i).comp.arity),
      (macroStateSeq nba ms0 w htrans i).comp.idxOf
          (acceptingRun nba w haccept i) = some pos_i ∧
      (acceptingRun nba w haccept) i
          ∈ (macroStateSeq nba ms0 w htrans i).comp.sets pos_i ∧
      (acceptingRun nba w haccept) (i + 1)
          ∈ nba.setImage
              ((macroStateSeq nba ms0 w htrans i).comp.sets pos_i) (w i) ∧
      (acceptingRun nba w haccept) (i + 1)
          ∈ reducedSucc nba (macroStateSeq nba ms0 w htrans i).comp p (w i) ∧
      (p : ℕ) ≤ (pos_i : ℕ) := by
  let ρ := acceptingRun nba w haccept
  let c_i := (macroStateSeq nba ms0 w htrans i).comp
  have h_rc_i := run_containment nba w haccept ms0 hinit htrans i
  have h_tr := acceptingRun_trans nba w haccept i
  -- ρ i is at position pos_i in c_i
  have h_pos_i : ∃ pos_i : Fin c_i.arity,
      c_i.idxOf (ρ i) = some pos_i ∧ ρ i ∈ c_i.sets pos_i := by
    rw [Component.Q_t, Set.mem_iUnion] at h_rc_i
    obtain ⟨pos_i, hpos_i⟩ := h_rc_i
    refine ⟨pos_i, ?_, hpos_i⟩
    have h : ∃ j : Fin c_i.arity, ρ i ∈ c_i.sets j := ⟨pos_i, hpos_i⟩
    show (if h : ∃ j : Fin c_i.arity, ρ i ∈ c_i.sets j
          then some (Classical.choose h) else none) = some pos_i
    rw [dif_pos h]
    apply congrArg
    exact c_i.idxOf_unique (Classical.choose_spec h) hpos_i
  obtain ⟨pos_i, hidx_i, h_rho_in_pos_i⟩ := h_pos_i
  -- ρ(i+1) ∈ setImage(c_i.sets pos_i, w i)
  have h_img_pos : ρ (i+1) ∈ nba.setImage (c_i.sets pos_i) (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rho_in_pos_i, h_tr⟩
  -- ρ(i+1) ∈ ⋃_j reducedSucc(c_i, j, w i) = setImage(c_i.Q_t, w i)
  have h_img_qt : ρ (i+1) ∈ nba.setImage c_i.Q_t (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rc_i, h_tr⟩
  have h_eq_union : (⋃ j : Fin c_i.arity, reducedSucc nba c_i j (w i))
      = nba.setImage c_i.Q_t (w i) :=
    reducedSucc_union_eq_image nba c_i (w i)
  rw [← h_eq_union] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  -- p ≤ pos_i (if pos_i < p, then S_{pos_i} ⊆ leftUnion p, so
  -- setImage(S_{pos_i}) ⊆ setImage(leftUnion p), contradicting reducedSucc)
  have hp_le : (p : ℕ) ≤ (pos_i : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_i : ℕ) < p := by omega
    have h_subset : c_i.sets pos_i ⊆ leftUnion c_i p := by
      intro q hq
      simp only [leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_i, hp_gt⟩, hq⟩
    have h_img_subset : nba.setImage (c_i.sets pos_i) (w i)
        ⊆ nba.setImage (leftUnion c_i p) (w i) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    have h_in_left : ρ (i+1) ∈ nba.setImage (leftUnion c_i p) (w i) :=
      h_img_subset h_img_pos
    rw [reducedSucc] at hp_reduced
    exact absurd h_in_left hp_reduced.2
  exact ⟨pos_i, p, hidx_i, h_rho_in_pos_i, h_img_pos, hp_reduced, hp_le⟩

/-- **The rank names of a live component are dense (WP-D):** for `i ≥ 1` the
    component is a `normalize`-output, so every `v < arity` is some position's
    rank.  No hypothesis on the initial macro-state. -/
lemma macroStateSeq_rank_density (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi : 1 ≤ i) (v : ℕ)
    (hv : v < (macroStateSeq nba ms0 w htrans i).comp.arity) :
    ∃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
      ((macroStateSeq nba ms0 w htrans i).comp.rank j : ℕ) = v := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [macroStateSeq_succ nba ms0 w htrans i'] at hv ⊢
  set S := (prune (step nba (macroStateSeq nba ms0 w htrans i').comp
    (w i'))).slice with hS
  -- the component's arity is the normalized slice's length (rfl)
  have h_arity : (macroTransitionMS nba (macroStateSeq nba ms0 w htrans i')
      (w i') (htrans i' (macroStateSeq nba ms0 w htrans i'))).comp.arity
      = (normalize S).length := by
    show (macroTransitionMS nba (macroStateSeq nba ms0 w htrans i')
      (w i') (htrans i' (macroStateSeq nba ms0 w htrans i'))).comp.arity
      = (normalize (prune (step nba (macroStateSeq nba ms0 w htrans i').comp
        (w i'))).slice).length
    rfl
  have hvns : v < S.length := by
    rw [← normalize_length]
    exact h_arity ▸ hv
  have h_inj : ∀ (a b : ℕ) (ha : a < S.length) (hb : b < S.length), a ≠ b →
      (S[a]'ha).r ≠ (S[b]'hb).r := by
    intro a b ha hb hab hcon
    have hpw : (S.map (·.r)).Pairwise (· ≠ ·) :=
      prune_ranks_nodup (step nba (macroStateSeq nba ms0 w htrans i').comp (w i'))
        (step_ranks_nodup_gen nba (macroStateSeq nba ms0 w htrans i').comp (w i'))
    have hmap_len : (S.map (·.r)).length = S.length := by simp
    have hget_a : (S.map (·.r))[a]'(by rw [hmap_len]; exact ha) = (S[a]'ha).r := by
      simp only [List.getElem_map]
    have hget_b : (S.map (·.r))[b]'(by rw [hmap_len]; exact hb) = (S[b]'hb).r := by
      simp only [List.getElem_map]
    by_contra hne
    have hlt : a < b ∨ b < a := by omega
    rcases hlt with hlt | hgt
    · have := List.pairwise_iff_getElem.mp hpw a b (by rw [hmap_len]; exact ha)
        (by rw [hmap_len]; exact hb) hlt
      rw [hget_a, hget_b] at this
      exact absurd hcon this
    · have := List.pairwise_iff_getElem.mp hpw b a (by rw [hmap_len]; exact hb)
        (by rw [hmap_len]; exact ha) hgt
      rw [hget_b, hget_a] at this
      exact absurd hcon.symm this
  obtain ⟨i₀, hi₀, hrank⟩ := normalize_rank_surjective S h_inj v hvns
  refine ⟨⟨i₀, by rw [h_arity, normalize_length]; exact hi₀⟩, ?_⟩
  rw [macroTransitionMS_rank_eq_r nba (macroStateSeq nba ms0 w htrans i')
    (w i') (htrans i' (macroStateSeq nba ms0 w htrans i'))
    (⟨i₀, by rw [h_arity, normalize_length]; exact hi₀⟩ :
      Fin (macroTransitionMS nba (macroStateSeq nba ms0 w htrans i')
        (w i') (htrans i' (macroStateSeq nba ms0 w htrans i'))).comp.arity)]
  exact hrank

set_option maxHeartbeats 800000 in
/-- **D1 step-part (extracted verbatim from hmono_step — thesis
    det:1466–1496), room-free:** the transition only improves the run's
    profile at level `k`, given `k ≤ domRank` (no rank `< k` is active).
    All the former `hpool`/`hfrozen` room uses are absorbed: the four
    `h_classify` callers use B3's disjunction directly, the ≥k seam floors
    use `ns_rank_ge_k_of_pruned_ge_poolSize` (with `k ≤ arity` from
    `rank p ≥ k` + poolSize = arity for live components), the rank-p<k
    LC comparison uses the consolidated → green → `≥ domRank` route, and the
    LC chain closes via `profileLEk_append_ge`/`profileLEk_append_lt`
    (`rank u_lc` ≥/`<` k both close the step). -/
lemma step_profile_mono (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i : ℕ) (hi1 : 0 < i)
    (hdom : k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank)
    (p : Fin (macroStateSeq nba ms0 w htrans i).comp.arity)
    (hp_reduced : (acceptingRun nba w haccept) (i + 1)
        ∈ reducedSucc nba (macroStateSeq nba ms0 w htrans i).comp p (w i)) :
    profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (rankProfile (macroStateSeq nba ms0 w htrans i).comp p) := by
  let ρ := acceptingRun nba w haccept
  let ms_i := macroStateSeq nba ms0 w htrans i
  let c_i := ms_i.comp
  let poolSize := ms_i.poolSize
  have hdom_i : k ≤ (prune (step nba c_i (w i))).domRank := hdom
  -- the old component's rank names are dense (i >= 1) — feeds the seam helper
  have hsurj : ∀ v : ℕ, v < c_i.arity → ∃ j : Fin c_i.arity, (c_i.rank j : ℕ) = v :=
    macroStateSeq_rank_density nba ms0 w htrans i hi1
  have h_rc_i1 := run_containment nba w haccept ms0 hinit htrans (i + 1)
  -- p's type atom vs the body's let-atom: re-derive the Fin bound against
  -- `c_i.arity` so omega sees ONE atom (the statement's expanded
  -- `macroStateSeq … .comp.arity` is only defeq, not syntactically equal).
  have hp_arity : (p : ℕ) < c_i.arity := p.isLt
  -- Pipeline setup
  let ps := step nba c_i (w i)
  let pr := prune ps
  let ns := normalize pr.slice
  have hps_nodup : (ps.map (·.r)).Nodup := step_ranks_nodup_gen nba c_i (w i)
  have hpr_nodup : ((pr.slice).map (·.r)).Nodup := prune_ranks_nodup ps hps_nodup
  -- Injectivity for normalize lemmas
  have h_inj : ∀ (a b : ℕ) (ha : a < pr.slice.length) (hb : b < pr.slice.length),
      a ≠ b → (pr.slice[a]'ha).r ≠ (pr.slice[b]'hb).r := by
    intro a b ha hb hab hcon
    have hpw : (pr.slice.map (·.r)).Pairwise (· ≠ ·) := hpr_nodup
    have hmap_len : (pr.slice.map (·.r)).length = pr.slice.length := by simp
    have hget_a : (pr.slice.map (·.r))[a]'(by rw [hmap_len]; exact ha) = (pr.slice[a]'ha).r := by
      simp only [List.getElem_map]
    have hget_b : (pr.slice.map (·.r))[b]'(by rw [hmap_len]; exact hb) = (pr.slice[b]'hb).r := by
      simp only [List.getElem_map]
    by_contra hne
    have hlt : a < b ∨ b < a := by omega
    rcases hlt with hlt | hgt
    · have := List.pairwise_iff_getElem.mp hpw a b (by rw [hmap_len]; exact ha) (by rw [hmap_len]; exact hb) hlt
      rw [hget_a, hget_b] at this
      exact absurd hcon this
    · have := List.pairwise_iff_getElem.mp hpw b a (by rw [hmap_len]; exact hb) (by rw [hmap_len]; exact ha) hgt
      rw [hget_b, hget_a] at this
      exact absurd hcon.symm this
  -- The step output has the right-child entry of p
  have h_rc_mem : ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ ∈ ps :=
    rightChild_rank_is_original nba c_i p (w i)
  -- Shared machinery (used by both the left- and right-child cases):
  -- the transition component, the position map ψ, and the ANC <k correspondence.
  have hns_len : ns.length = pr.slice.length := normalize_length pr.slice
  let c_i1 := macroTransitionMS nba ms_i (w i) (htrans i ms_i)
  have hc_i1_arity : c_i1.comp.arity = ns.length := by
    show (macroTransitionMS nba ms_i (w i) (htrans i ms_i)).comp.arity = ns.length
    rfl
  have hdom_ps : k ≤ (prune ps).domRank := hdom_i
  have h_parent_stays : ∀ j : Fin c_i.arity, (c_i.rank j : ℕ) < k →
      ∀ q : Fin c_i.arity, c_i.parent j = some q → (c_i.rank q : ℕ) < k := by
    intro j hjk q hpar; have := parent_rank_lt c_i hpar; omega
  open Classical in
  let ψ : Fin c_i.arity → Fin c_i1.comp.arity := fun j =>
    if hjk : (c_i.rank j : ℕ) < k then
      have h_surv := rc_survives_position nba c_i (w i) k j hdom_ps hjk
      have h_idx : h_surv.choose < c_i1.comp.arity := by
        have h := h_surv.choose_spec.choose
        have h3 : c_i1.comp.arity = pr.slice.length := hc_i1_arity.trans hns_len
        exact h.trans_eq h3.symm
      ⟨h_surv.choose, h_idx⟩
    else ⟨0, c_i1.comp.arity_pos⟩
  have h_len_ns_of : ∀ (i' : Fin c_i1.comp.arity),
      i'.val < ((normalize (prune (step nba c_i (w i))).slice).length) := by
    intro i'
    have h1 : i'.val < c_i1.comp.arity := i'.isLt
    exact h1.trans_eq (hc_i1_arity)
  -- Component rank = NS rank at the same index (shared ∀-form; used by both cases).
  have h_c1_rank_ns : ∀ (i' : Fin c_i1.comp.arity),
      (c_i1.comp.rank i' : ℕ) =
      ((normalize (prune (step nba c_i (w i))).slice).get
        (⟨i'.val, h_len_ns_of i'⟩ :
        Fin (normalize (prune (step nba c_i (w i))).slice).length)).r := by
    intro i'
    have h_key := macroTransitionMS_rank_eq_r nba ms_i (w i)
      (htrans i ms_i) i'
    simp only [List.get_eq_getElem] at h_key
    convert h_key using 2 <;> rfl
  have h_ψ_rank : ∀ j, (c_i.rank j : ℕ) < k →
      (c_i1.comp.rank (ψ j) : ℕ) ≤ (c_i.rank j : ℕ) := by
    intro j hjk
    have h_val : (ψ j).val =
        (rc_survives_position nba c_i (w i) k j hdom_ps hjk).choose := by
      unfold ψ
      rw [dif_pos hjk]
    -- c_i1.comp = hpsiComponent (same wrapper, rfl), so delegate to the
    -- general hpsi_rank_gen with the local ψ:
    have hc1_rank_get : ∀ (i' : Fin c_i1.comp.arity),
        (c_i1.comp.rank i' : ℕ) =
        ((normalize (prune (step nba c_i (w i))).slice).get
          (⟨i'.val, h_len_ns_of i'⟩ :
          Fin (normalize (prune (step nba c_i (w i))).slice).length)).r := by
      intro i'
      have h_key := macroTransitionMS_rank_eq_r nba ms_i (w i)
        (htrans i ms_i) i'
      simp only [List.get_eq_getElem] at h_key
      convert h_key using 2 <;> rfl
    exact hpsi_rank_gen nba c_i (w i) c_i1.comp (htrans i ms_i) hc_i1_arity
      hc1_rank_get k hdom_ps h_inj hjk ψ h_val

  have h_pos : 0 < (normalize (prune (step nba ms_i.comp (w i))).slice).length :=
    htrans i ms_i
  have hc_i1_pr : c_i1.comp.arity = pr.slice.length := hc_i1_arity.trans hns_len
  have h_ψ_pr_lt : ∀ j', (c_i.rank j' : ℕ) < k → (ψ j').val < pr.slice.length := by
    intro j' hjk'; rw [← hc_i1_pr]; exact (ψ j').isLt
  have h_ψ_val : ∀ j' (hjk' : (c_i.rank j' : ℕ) < k),
      (ψ j').val = (rc_survives_position nba c_i (w i) k j' hdom_ps hjk').choose := by
    intro j' hjk'; unfold ψ; rw [dif_pos hjk']
  have h_ψ_s : ∀ j' (hjk' : (c_i.rank j' : ℕ) < k),
      (pr.slice.get ⟨(ψ j').val, h_ψ_pr_lt j' hjk'⟩).s = rightChild nba c_i j' (w i) := by
    intro j' hjk'
    have h_surv := rc_survives_position nba c_i (w i) k j' hdom_ps hjk'
    obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
      rc_survives_position_exact nba c_i (w i) k j' hdom_ps hjk'
    have hinj := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
    have h_surv_s : (pr.slice.get ⟨h_surv.choose, h_surv.choose_spec.choose⟩).s =
        rightChild nba c_i j' (w i) := h_surv.choose_spec.choose_spec.1
    have h_choose_eq_idx : h_surv.choose = idx :=
      hinj h_surv.choose idx h_surv.choose_spec.choose hidx (h_surv_s.trans hidx_s.symm)
    have h_val_eq_idx : (ψ j').val = idx :=
      (h_ψ_val j' hjk').trans h_choose_eq_idx
    subst h_val_eq_idx
    exact hidx_s
  have h_ψ_r_exact : ∀ j' (hjk' : (c_i.rank j' : ℕ) < k),
      (pr.slice.get ⟨(ψ j').val, h_ψ_pr_lt j' hjk'⟩).r = (c_i.rank j' : ℕ) := by
    intro j' hjk'
    have h_surv := rc_survives_position nba c_i (w i) k j' hdom_ps hjk'
    obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
      rc_survives_position_exact nba c_i (w i) k j' hdom_ps hjk'
    have h_ψ_s' : (pr.slice.get ⟨(ψ j').val, h_ψ_pr_lt j' hjk'⟩).s = rightChild nba c_i j' (w i) :=
      h_ψ_s j' hjk'
    have hinj := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
    have h_eq_pos : (ψ j').val = idx :=
      hinj (ψ j').val idx (h_ψ_pr_lt j' hjk') hidx (h_ψ_s'.trans hidx_s.symm)
    have : (pr.slice.get ⟨(ψ j').val, h_ψ_pr_lt j' hjk'⟩).r =
        (pr.slice.get ⟨idx, hidx⟩).r := by subst h_eq_pos; rfl
    rw [this, hidx_r]
  have h_ψ_pos_lt : ∀ j₁ j₂, (c_i.rank j₁ : ℕ) < k → (c_i.rank j₂ : ℕ) < k →
      (j₁ : ℕ) < (j₂ : ℕ) → (ψ j₁ : ℕ) < (ψ j₂ : ℕ) := by
    intro j₁ j₂ hj₁ hj₂ hjj
    exact rc_pos_monotone nba c_i (w i) k hdom_ps j₁ j₂ hj₁ hj₂ hjj
      (ψ j₁).val (h_ψ_pr_lt j₁ hj₁) (h_ψ_s j₁ hj₁)
      (ψ j₂).val (h_ψ_pr_lt j₂ hj₂) (h_ψ_s j₂ hj₂)
  -- B3's disjunction (no poolSize bound — regime-safe): a pruned rank < k is
  -- an old right-child rank or a fresh left-child rank (>= poolSize).
  have h_classify : ∀ (z : ℕ) (hz : z < (prune ps).slice.length),
      (pr.slice[z]'hz).r < k →
      (∃ m : Fin c_i.arity, (pr.slice[z]'hz).r = (c_i.rank m : ℕ))
        ∨ (macroStateSeq nba ms0 w htrans i).poolSize ≤ (pr.slice[z]'hz).r := by
    intro z hz hr_z
    exact pruned_lt_domRank_origin nba c_i (w i) k hdom_ps _
      (List.mem_map.mpr ⟨pr.slice[z]'hz, List.getElem_mem hz, rfl⟩) hr_z
  have h_rank_def : ∀ (i' : Fin c_i1.comp.arity),
      (c_i1.comp.rank i' : ℕ) = (ns.get ⟨i'.val, (by rw [← hc_i1_arity]; exact i'.isLt)⟩).r := by
    intro i'
    have := macroTransitionMS_rank_eq_r nba ms_i (w i) h_pos i'
    simp only [List.get_eq_getElem] at this
    convert this using 2 <;> rfl
  have h_norm_lt_iff : ∀ (a b : Fin c_i1.comp.arity),
      (pr.slice[a]'(by rw [← hc_i1_pr]; exact a.isLt)).r <
      (pr.slice[b]'(by rw [← hc_i1_pr]; exact b.isLt)).r ↔
      (c_i1.comp.rank a : ℕ) < (c_i1.comp.rank b : ℕ) := by
    intro a b
    have ha : a.val < pr.slice.length := by rw [← hc_i1_pr]; exact a.isLt
    have hb : b.val < pr.slice.length := by rw [← hc_i1_pr]; exact b.isLt
    have hns_a : a.val < ns.length := hns_len ▸ ha
    have hns_b : b.val < ns.length := hns_len ▸ hb
    have ha_rk : (c_i1.comp.rank a : ℕ) = (ns.get ⟨a.val, hns_a⟩).r := h_rank_def a
    have hb_rk : (c_i1.comp.rank b : ℕ) = (ns.get ⟨b.val, hns_b⟩).r := h_rank_def b
    constructor
    · intro hlt
      have h : (ns.get ⟨a.val, hns_a⟩).r < (ns.get ⟨b.val, hns_b⟩).r :=
        (normalize_rank_lt_iff pr.slice a.val b.val ha hb h_inj).mp hlt
      omega
    · intro hlt
      have h : (ns.get ⟨a.val, hns_a⟩).r < (ns.get ⟨b.val, hns_b⟩).r := by omega
      exact (normalize_rank_lt_iff pr.slice a.val b.val ha hb h_inj).mpr h
  have h_norm_le_iff : ∀ (a b : Fin c_i1.comp.arity),
      (pr.slice[a]'(by rw [← hc_i1_pr]; exact a.isLt)).r ≤
      (pr.slice[b]'(by rw [← hc_i1_pr]; exact b.isLt)).r ↔
      (c_i1.comp.rank a : ℕ) ≤ (c_i1.comp.rank b : ℕ) := by
    intro a b
    have ha : a.val < pr.slice.length := by rw [← hc_i1_pr]; exact a.isLt
    have hb : b.val < pr.slice.length := by rw [← hc_i1_pr]; exact b.isLt
    have hns_a : a.val < ns.length := hns_len ▸ ha
    have hns_b : b.val < ns.length := hns_len ▸ hb
    have ha_rk : (c_i1.comp.rank a : ℕ) = (ns.get ⟨a.val, hns_a⟩).r := h_rank_def a
    have hb_rk : (c_i1.comp.rank b : ℕ) = (ns.get ⟨b.val, hns_b⟩).r := h_rank_def b
    constructor
    · intro hle
      have h : (ns.get ⟨a.val, hns_a⟩).r ≤ (ns.get ⟨b.val, hns_b⟩).r :=
        (normalize_rank_le_iff pr.slice a.val b.val ha hb h_inj).mp hle
      omega
    · intro hle
      have h : (ns.get ⟨a.val, hns_a⟩).r ≤ (ns.get ⟨b.val, hns_b⟩).r := by omega
      exact (normalize_rank_le_iff pr.slice a.val b.val ha hb h_inj).mpr h

  have h_ψ_parent : ∀ j, (c_i.rank j : ℕ) < k →
      c_i1.comp.parent (ψ j) = Option.map ψ (c_i.parent j) := by
    intro j hjk
    -- Main case split on c_i.parent j
    by_cases hpar : c_i.parent j = none
    · -- None case: no smaller rank to the right of j in c_i
      rw [hpar, Option.map_none]
      by_contra hne
      obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne
      have hz'_eq : c_i1.comp.parent (ψ j) = some z' := hz'.symm
      have h_psi_lt_z : (ψ j : ℕ) < z' := parent_right_of c_i1.comp hz'_eq
      have h_rk_z_lt : c_i1.comp.rank z' < c_i1.comp.rank (ψ j) :=
        parent_rank_lt c_i1.comp hz'_eq
      have h_rk_psi_le : (c_i1.comp.rank (ψ j) : ℕ) ≤ (c_i.rank j : ℕ) :=
        h_ψ_rank j hjk
      have h_rk_z_lt_k : (c_i1.comp.rank z' : ℕ) < k := by
        have : (c_i1.comp.rank z' : ℕ) < (c_i1.comp.rank (ψ j) : ℕ) :=
          Fin.lt_def.mpr h_rk_z_lt
        omega
      have hz'_pr : z'.val < pr.slice.length := by
        rw [← hc_i1_pr]; exact z'.isLt
      have h_psi_pr : (ψ j).val < pr.slice.length := h_ψ_pr_lt j hjk
      have h_pr_z_lt_psi : (pr.slice[z'.val]'hz'_pr).r < (pr.slice[(ψ j).val]'h_psi_pr).r :=
        h_norm_lt_iff z' (ψ j) |>.mpr (Fin.lt_def.mpr h_rk_z_lt)
      have h_pr_psi_r : (pr.slice[(ψ j).val]'h_psi_pr).r = (c_i.rank j : ℕ) :=
        h_ψ_r_exact j hjk
      have h_pr_z_lt_k : (pr.slice[z'.val]'hz'_pr).r < k := by
        rw [h_pr_psi_r] at h_pr_z_lt_psi; omega
      rcases h_classify z'.val hz'_pr h_pr_z_lt_k with ⟨m, hm_rk⟩ | hfresh
      · have hm_lt_k : (c_i.rank m : ℕ) < k := by rw [← hm_rk]; exact h_pr_z_lt_k
        have h_psi_m_pr : (pr.slice[(ψ m).val]'(h_ψ_pr_lt m hm_lt_k)).r = (c_i.rank m : ℕ) :=
          h_ψ_r_exact m hm_lt_k
        have h_z_eq_psi_m : z'.val = (ψ m).val := by
          by_contra hne_zm
          exact h_inj z'.val (ψ m).val hz'_pr (h_ψ_pr_lt m hm_lt_k) hne_zm
            (by rw [h_psi_m_pr, hm_rk])
        have h_psi_j_lt_psi_m : (ψ j : ℕ) < (ψ m : ℕ) := by
          have : (ψ m : ℕ) = z'.val := h_z_eq_psi_m.symm
          omega
        have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
          by_contra hne_jm
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
          · have := h_ψ_pos_lt m j hm_lt_k hjk hmlt; omega
          · have : m = j := Fin.ext hmeq; subst this; omega
        have h_rank_le : c_i.rank j ≤ c_i.rank m :=
          parent_none_no_smaller c_i hpar h_j_lt_m
        have h_pr_z_r : (pr.slice[z'.val]'hz'_pr).r = (c_i.rank m : ℕ) := hm_rk
        rw [h_pr_z_r, h_pr_psi_r] at h_pr_z_lt_psi
        have : (c_i.rank j : ℕ) ≤ (c_i.rank m : ℕ) := Fin.le_def.mpr h_rank_le
        omega
      · -- fresh left-child rank: >= poolSize > c_i.rank j > the slot's rank
        have hlt_pool : (c_i.rank j : ℕ)
            < (macroStateSeq nba ms0 w htrans i).poolSize := (c_i.rank j).isLt
        omega
    · -- Some case: c_i.parent j = some q
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
      have hpar_eq : c_i.parent j = some q := hq.symm
      rw [hpar_eq, Option.map_some]
      have hj_lt_q : (j : ℕ) < q := parent_right_of c_i hpar_eq
      have hq_rk_lt : c_i.rank q < c_i.rank j := parent_rank_lt c_i hpar_eq
      have hq_lt_k : (c_i.rank q : ℕ) < k := h_parent_stays j hjk q hpar_eq
      have h_psi_lt : (ψ j : ℕ) < (ψ q : ℕ) :=
        h_ψ_pos_lt j q hjk hq_lt_k hj_lt_q
      have h_psi_pr_j : (ψ j).val < pr.slice.length := h_ψ_pr_lt j hjk
      have h_psi_pr_q : (ψ q).val < pr.slice.length := h_ψ_pr_lt q hq_lt_k
      have h_pr_q_r : (pr.slice[(ψ q).val]'h_psi_pr_q).r = (c_i.rank q : ℕ) :=
        h_ψ_r_exact q hq_lt_k
      have h_pr_j_r : (pr.slice[(ψ j).val]'h_psi_pr_j).r = (c_i.rank j : ℕ) :=
        h_ψ_r_exact j hjk
      have h_pr_q_lt_j : (pr.slice[(ψ q).val]'h_psi_pr_q).r < (pr.slice[(ψ j).val]'h_psi_pr_j).r := by
        rw [h_pr_q_r, h_pr_j_r]; exact Fin.lt_def.mpr hq_rk_lt
      have h_rk_q_lt_j : (c_i1.comp.rank (ψ q) : ℕ) < (c_i1.comp.rank (ψ j) : ℕ) :=
        h_norm_lt_iff (ψ q) (ψ j) |>.mp h_pr_q_lt_j
      have hmin : ∀ (k' : Fin c_i1.comp.arity),
          (ψ j : ℕ) < k' → (k' : ℕ) < (ψ q : ℕ) →
          c_i1.comp.rank (ψ j) ≤ c_i1.comp.rank k' := by
        intro k' hkj' hkq'
        have hk'_pr : k'.val < pr.slice.length := by rw [← hc_i1_pr]; exact k'.isLt
        by_cases hr_k' : (pr.slice[k'.val]'hk'_pr).r < k
        · rcases h_classify k'.val hk'_pr hr_k' with ⟨m, hm_rk⟩ | hfresh
          · have hm_lt_k : (c_i.rank m : ℕ) < k := by rw [← hm_rk]; exact hr_k'
            have h_psi_m_pr : (pr.slice[(ψ m).val]'(h_ψ_pr_lt m hm_lt_k)).r
                = (c_i.rank m : ℕ) := h_ψ_r_exact m hm_lt_k
            have h_k'_eq_psi_m : k'.val = (ψ m).val := by
              by_contra hne_km
              exact h_inj k'.val (ψ m).val hk'_pr (h_ψ_pr_lt m hm_lt_k) hne_km
                (by rw [h_psi_m_pr, hm_rk])
            have h_psi_j_lt_m : (ψ j : ℕ) < (ψ m : ℕ) := by
              have : (ψ m : ℕ) = k'.val := h_k'_eq_psi_m.symm; omega
            have h_psi_m_lt_q : (ψ m : ℕ) < (ψ q : ℕ) := by
              have : (ψ m : ℕ) = k'.val := h_k'_eq_psi_m.symm; omega
            have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
              by_contra hne_jm
              rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
              · have := h_ψ_pos_lt m j hm_lt_k hjk hmlt; omega
              · have : m = j := Fin.ext hmeq; subst this; omega
            have h_m_lt_q : (m : ℕ) < (q : ℕ) := by
              by_contra hne_mq
              rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_mq) with hqlt | hmeq
              · have := h_ψ_pos_lt q m hq_lt_k hm_lt_k hqlt; omega
              · have : q = m := Fin.ext hmeq; subst this; omega
            have h_rk_j_le_m : c_i.rank j ≤ c_i.rank m :=
              parent_interval c_i hpar_eq h_j_lt_m h_m_lt_q
            have h_pr_k'_r : (pr.slice[k'.val]'hk'_pr).r = (c_i.rank m : ℕ) := hm_rk
            have h_pr_j_val : (pr.slice[(ψ j).val]'h_psi_pr_j).r = (c_i.rank j : ℕ) := h_pr_j_r
            have h_le_pr : (pr.slice[(ψ j).val]'h_psi_pr_j).r
                ≤ (pr.slice[k'.val]'hk'_pr).r := by
              rw [h_pr_j_val, h_pr_k'_r]; exact Fin.le_def.mpr h_rk_j_le_m
            exact h_norm_le_iff (ψ j) k' |>.mp h_le_pr
          · -- fresh left-child rank: >= poolSize > c_i.rank j = pr[ψ j].r
            have hlt_pool : (c_i.rank j : ℕ)
                < (macroStateSeq nba ms0 w htrans i).poolSize := (c_i.rank j).isLt
            have h_pr_j_val : (pr.slice[(ψ j).val]'h_psi_pr_j).r = (c_i.rank j : ℕ) := h_pr_j_r
            have h_le_pr : (pr.slice[(ψ j).val]'h_psi_pr_j).r
                ≤ (pr.slice[k'.val]'hk'_pr).r := by omega
            exact h_norm_le_iff (ψ j) k' |>.mp h_le_pr
        · have h_pr_j_val : (pr.slice[(ψ j).val]'h_psi_pr_j).r = (c_i.rank j : ℕ) := h_pr_j_r
          have h_le_pr : (pr.slice[(ψ j).val]'h_psi_pr_j).r ≤ (pr.slice[k'.val]'hk'_pr).r := by
            rw [h_pr_j_val]; have : (pr.slice[k'.val]'hk'_pr).r ≥ k := Nat.not_lt.mp hr_k'; omega
          exact h_norm_le_iff (ψ j) k' |>.mp h_le_pr
      exact parent_eq_some c_i1.comp h_psi_lt (Fin.lt_def.mpr h_rk_q_lt_j) hmin

  -- WP-1, the ≥k survivor lemma (the RC ≥k core, generalized over the
  -- surviving slot): if `u` is a surviving slot whose step-entry sits at
  -- step-index `J ∈ [2p, 2p+1]` (nonempty), with the survivor floor
  -- `k ≤ rank₁ u` and the rank bound `pr[u].r ≤ rank p`, then
  -- `profileLEk k (rp c₁ u) (rp c_i p)`.  Instantiated by the right-child
  -- ≥k seam (u = RC(p) survivor at J = 2p+1) and by the left-child ≥k seam
  -- (u = RC(p) survivor via within-component monotonicity, or the LC(p)
  -- survivor when RC(p) is empty and the LC entry absorbs it, at J = 2p).
  have h_gek : ∀ (u : Fin c_i1.comp.arity) (J : ℕ),
      k ≤ (c_i.rank p : ℕ) →
      (hu_raw_mem : u.val < pr.slice.length) →
      (hu_sigma : u.val = ((ps.take J).filter (·.s.Nonempty)).length) →
      (hJ : J < ps.length) → (hJne : (ps[J]'hJ).s.Nonempty) →
      (hJp₁ : 2*(p:ℕ) ≤ J) → (hJp₂ : J ≤ 2*(p:ℕ)+1) →
      (hu_raw_r : pr.slice[u.val].r ≤ (c_i.rank p : ℕ)) →
      (hu_ge : k ≤ (c_i1.comp.rank u : ℕ)) →
    profileLEk k (rankProfile c_i1.comp u) (rankProfile c_i p) := by
      intro u J h_ge hu_raw_mem hu_sigma hJ hJne hJp₁ hJp₂ hu_raw_r hu_ge
      -- Facts bound by the ∀-statement: h_ge (k ≤ rank p), hu_raw_mem,
      -- hu_sigma (u.val = σ(J)), hJ/hJne (the nonempty step-entry at
      -- J ∈ [2p, 2p+1]), hJp₁/hJp₂, hu_raw_r (pr[u].r ≤ rank p) and the
      -- survivor floor h_rank_u_ge.  Derived here: the dense-rank bridge.
      have hu_ns : u.val < ns.length := hns_len ▸ hu_raw_mem
      have h_rank_def : (c_i1.comp.rank u : ℕ) = (ns.get ⟨u.val, hu_ns⟩).r :=
        h_c1_rank_ns u
      have h_norm_le : (ns.get ⟨u.val, hu_ns⟩).r ≤ (pr.slice.get ⟨u.val, hu_raw_mem⟩).r := by
        have h1 := normalize_dense_rank_le pr.slice u.val hu_raw_mem h_inj
        convert h1 using 1 <;> rfl
      have h_rank_u_le : (c_i1.comp.rank u : ℕ) ≤ (c_i.rank p : ℕ) := by
        rw [h_rank_def]; exact Nat.le_trans h_norm_le hu_raw_r
      -- Use profileLEk_append_ge + profileLEk_refl + profileLEk_trans
      -- rp c_i p = rp c_i (parent p) ++ [c_i.rank p] (if parent exists)
      -- profileLEk k (rp c_i (parent p)) (rp c_i p) since kcut same (rank p ≥ k dropped)
      -- Need: profileLEk k (rp c_i1 u) (rp c_i (parent p))
      -- If parent p has rank < k: this is cross_component_profileLEk_chain (but ψ not in scope)
      -- Direct: profileLEk k (rp c_i1 u) (rp c_i p) by showing kcut ≤
      -- Since rank p ≥ k: kcut(rp c_i p) = kcut of <k prefix of p's ancestors
      -- Since rank u ≤ rank p: either rank u ≥ k (kcut same) or rank u < k (kcut longer)
      -- In both cases profileLEk holds
      -- Use: profileLEk_append_ge gives profileLEk k (rp c_i p) (prefix) where prefix = rp without [rank p]
      -- And profileLEk_refl + profileLEk_trans
      -- Actually: profileLEk k (prefix ++ [r]) prefix (profileLEk_append_ge, r ≥ k)
      -- And profileLEk k (rp c_i1 u) prefix is what we need — but prefix is rp c_i (parent p)
      -- Without ψ, use the rank bound directly:
      -- If c_i1.comp.rank u ≥ k: kcut(rp c_i1 u) = kcut of u's <k ancestors = kcut of p's <k ancestors = kcut(rp c_i p)
      -- If c_i1.comp.rank u < k: kcut(rp c_i1 u) = kcut of u's <k ancestors ++ [rank u] = kcut(rp c_i p) ++ [rank u]
      --   → profileLT (longer) → profileLEk
      -- This requires the ANC correspondence which needs ψ... but ψ is in the <k branch.
      -- However, the ANC correspondence is a GENERAL fact: <k ranks are exactly preserved through
      -- the pipeline (prune_preserves_low_rank_nonempty + normalize_dense_rank).
      -- The <k prefix of rp c_i1 u = the <k ancestors' ranks in c_i1 = the same ranks as in c_i
      --   (by exact rank preservation for <k entries).
      -- And the <k prefix of rp c_i p = the <k ancestors' ranks in c_i.
      -- So the k-cuts are equal or left is longer.
      -- For a direct proof, use profileLEk_refl when rank u ≥ k, and profileLT when rank u < k.
      -- But we need to know the parent chains correspond... which is the ANC machinery.
      -- Since we can't access ψ here, let's just use the rank bound + profileLEk_append_ge:
      by_cases hpar_p : c_i.parent p = none
      · -- p is root: rp c_i p = [c_i.rank p]; its kcut is [c_i.rank p]
        -- (rank p ≥ k, kcut_singleton), and every element of rp c₁ u is
        -- ≤ c₁.rank u ≤ rank p (survivor floor + dense-rank bound), so the
        -- k-cut comparison is a first-element comparison.
        rw [rankProfile_root c_i hpar_p]
        -- Survivor floor: k ≤ c₁.rank u (the RC(p) entry's rank is rank p
        -- or green ≥ domRank ≥ k; hfrozen lifts it to the dense rank).
        have h_rank_u_ge : k ≤ (c_i1.comp.rank u : ℕ) := hu_ge
        -- Every element of rp c₁ u is ≤ its last element c₁.rank u.
        have h_elems : ∀ x ∈ rankProfile c_i1.comp u,
            x ≤ (c_i1.comp.rank u : ℕ) := by
          have hpair := rankProfile_strictly_increasing c_i1.comp u
          have hlast := rankProfile_last c_i1.comp u
          intro x hx
          have hxl := pairwise_lt_le_getLast hpair x hx
          rw [hlast] at hxl
          simpa using hxl
        -- Decompose the profile into head + rest.
        have h_A_ne : rankProfile c_i1.comp u ≠ [] := by
          have h1 := rankProfile_nonempty c_i1.comp u
          intro h0
          rw [h0] at h1
          simpa using h1
        obtain ⟨a_head, A_rest, hA_cons⟩ := List.exists_cons_of_ne_nil h_A_ne
        have h_head_le : a_head ≤ (c_i1.comp.rank u : ℕ) :=
          h_elems a_head (by rw [hA_cons]; simp)
        have h_head_le_p : a_head ≤ (c_i.rank p : ℕ) := h_head_le.trans h_rank_u_le
        rw [hA_cons]
        by_cases h_head_k : a_head < k
        · -- head < k ≤ rank p: the kcut's head is a_head, so the k-cuts
          -- compare by their first elements.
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
          show profileLT (kcut k (a_head :: A_rest)) (kcut k [↑(c_i.rank p)]) ∨
               kcut k (a_head :: A_rest) = kcut k [↑(c_i.rank p)]
          rw [kcut_singleton, hkc_eq]
          exact Or.inl (profileLT_cons_singleton t (by omega))
        · -- head ≥ k: the kcut is the singleton [a_head]; compare singletons.
          have h_kc : kcut k (a_head :: A_rest) = [a_head] := by
            unfold kcut
            have hd : decide (a_head < k) = false := by simp; omega
            simp only [List.takeWhile_cons, hd, List.dropWhile_cons, hd]
            simp
          show profileLT (kcut k (a_head :: A_rest)) (kcut k [↑(c_i.rank p)]) ∨
               kcut k (a_head :: A_rest) = kcut k [↑(c_i.rank p)]
          rw [h_kc, kcut_singleton]
          by_cases h_eq : a_head = (c_i.rank p : ℕ)
          · exact Or.inr (by rw [h_eq])
          · exact Or.inl (profileLT_cons_singleton [] (by omega))
      · -- p has parent
        obtain ⟨parent_p, hpar_eq⟩ := Option.ne_none_iff_exists.mp hpar_p
        have hpar_eq : c_i.parent p = some parent_p := hpar_eq.symm
        rw [rankProfile_cons_parent c_i hpar_eq]
        -- goal: profileLEk k (rp c_i1 u) (rp c_i parent_p ++ [c_i.rank p])
        -- kcut(rp c_i parent_p ++ [c_i.rank p]) = kcut(rp c_i parent_p) (since rank p ≥ k)
        -- So profileLEk k (rp c_i1 u) (rp c_i parent_p) → profileLEk k (rp c_i1 u) (rp c_i parent_p ++ [rank p])
        -- via profileLEk_refl on the kcut level (same kcut)
        -- Need: profileLEk k (rp c_i1 u) (rp c_i parent_p)
        -- Survivor floor: k ≤ c₁.rank u (the RC(p) entry's rank is rank p ≥ k)
        have h_rank_u_ge : k ≤ (c_i1.comp.rank u : ℕ) := hu_ge
        by_cases hq_k : (c_i.rank parent_p : ℕ) < k
        · -- Case A: rank q < k — the boundary-parent fact c₁.parent u = ψ parent_p
          -- (α) step-index bounds for the RC entries at 2p+1 and 2q+1
          have hq21 : 2*(parent_p:ℕ)+1 < (step nba c_i (w i)).length := by
            obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
              (step_getElem?_rightChild nba c_i (w i) parent_p)
            exact hbound
          -- (β) RC(q)'s survivor slot (exists: rank q < k ≤ domRank)
          obtain ⟨ψq_idx, hψq_len, hψq_s, hψq_r⟩ :=
            rc_survives_position_exact nba c_i (w i) k parent_p hdom_ps hq_k
          have hrcq_s : ((step nba c_i (w i))[2*(parent_p:ℕ)+1]'hq21).s
              = rightChild nba c_i parent_p (w i) := by
            obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
              (step_getElem?_rightChild nba c_i (w i) parent_p)
            have hEq : ((step nba c_i (w i))[2*(parent_p:ℕ)+1]'hq21 : PreEntry Q) =
                ((step nba c_i (w i))[2*(parent_p:ℕ)+1]'hbound : PreEntry Q) := rfl
            rw [hEq, hget]
          have hne_rcq : ((step nba c_i (w i))[2*(parent_p:ℕ)+1]'hq21).s.Nonempty := by
            rw [hrcq_s, ← hψq_s]
            exact prune_keeps_nonempty ps _
              (List.get_mem _ _)
          -- (γ) survivor-slot identifications (σ-form)
          have hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s) :=
            step_pairwise_disjoint nba c_i (w i)
          have hψq_sigma : (ψ parent_p).val =
              ((ps.take (2*(parent_p:ℕ)+1)).filter (·.s.Nonempty)).length := by
            have hval : (ψ parent_p).val =
                (rc_survives_position nba c_i (w i) k parent_p hdom_ps hq_k).choose := by
              unfold ψ; rw [dif_pos hq_k]
            have hch := rc_survives_position nba c_i (w i) k parent_p hdom_ps hq_k
            have hchoose_eq : hch.choose =
                ((ps.take (2*(parent_p:ℕ)+1)).filter (·.s.Nonempty)).length :=
              prune_slice_slot_eq_filter_count ps hdisj_ps (2*(parent_p:ℕ)+1) hq21 hne_rcq
                hch.choose hch.choose_spec.choose
                ((hch.choose_spec.choose_spec.1).trans hrcq_s.symm)
            rw [hval, hchoose_eq]
          -- (δ) position order: u < ψ q
          have h_p_lt_q : (p:ℕ) < (parent_p:ℕ) := parent_right_of c_i hpar_eq
          have hu_lt_ψq : u.val < (ψ parent_p).val := by
            rw [hu_sigma, hψq_sigma]
            exact filter_nonempty_position_lt ps J (2*(parent_p:ℕ)+1)
              hJ hq21 (by omega) hJne
          -- (ε) window bound: every step-entry in (2p+1, 2q+1) has rank ≥ rank p
          have hpool_p : (c_i.rank p : ℕ) < poolSize := Fin.isLt _
          have hB_win : ∀ (j : ℕ), J < j → j < 2*(parent_p:ℕ)+1 →
              ∀ hj : j < (step nba c_i (w i)).length,
              (c_i.rank p : ℕ) ≤ ((step nba c_i (w i))[j]'hj).r := by
            intro j hj₁ hj₂ hj
            rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
            · -- even: j = 2*(j/2), the LC(j/2) entry, rank poolSize + j/2 > rank p
              have hj2 : j = 2 * (j / 2) := by
                have := Nat.div_add_mod j 2
                rw [hmod] at this
                omega
              have hr_arity : j / 2 < c_i.arity := by
                have h1 : j / 2 ≤ (parent_p:ℕ) := by omega
                exact Nat.lt_of_le_of_lt h1 parent_p.isLt
              have h1 : (step nba c_i (w i))[j]? =
                  some ⟨leftChild nba c_i (⟨j / 2, hr_arity⟩ : Fin c_i.arity) (w i),
                    poolSize + j / 2⟩ := by
                conv_lhs => rw [hj2]
                exact step_getElem?_leftChild nba c_i (w i) ⟨j / 2, hr_arity⟩
              obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
              have h2 : ((step nba c_i (w i))[j]'hj).r = poolSize + j / 2 := by
                have hEq : ((step nba c_i (w i))[j]'hj : PreEntry Q) =
                    ((step nba c_i (w i))[j]'h' : PreEntry Q) := rfl
                rw [hEq, hget']
              rw [h2]
              omega
            · -- odd: j = 2*(j/2) + 1, the RC(j/2) entry, rank = rank (j/2) ≥ rank p
              have hj2 : j = 2 * (j / 2) + 1 := by
                have := Nat.div_add_mod j 2
                rw [hmod] at this
                omega
              have hr_arity : j / 2 < c_i.arity := by
                have h1 : j / 2 ≤ (parent_p:ℕ) := by omega
                exact Nat.lt_of_le_of_lt h1 parent_p.isLt
              have h1 : (step nba c_i (w i))[j]? =
                  some ⟨rightChild nba c_i (⟨j / 2, hr_arity⟩ : Fin c_i.arity) (w i),
                    (c_i.rank ⟨j / 2, hr_arity⟩ : ℕ)⟩ := by
                conv_lhs => rw [hj2]
                exact step_getElem?_rightChild nba c_i (w i) ⟨j / 2, hr_arity⟩
              obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
              have h2 : ((step nba c_i (w i))[j]'hj).r = (c_i.rank ⟨j / 2, hr_arity⟩ : ℕ) := by
                have hEq : ((step nba c_i (w i))[j]'hj : PreEntry Q) =
                    ((step nba c_i (w i))[j]'h' : PreEntry Q) := rfl
                rw [hEq, hget']
              rw [h2]
              by_cases hkp : j / 2 = p
              · rw [show (⟨j / 2, hr_arity⟩ : Fin c_i.arity) = p from
                  Fin.ext (by omega)]
              · have hpi := parent_interval c_i hpar_eq
                  (k := ⟨j / 2, hr_arity⟩) (by simp only [Fin.val_mk]; omega)
                  (by simp only [Fin.val_mk]; omega)
                simpa using hpi
          -- (ζ) minimality: every slot strictly between u and ψ q has rank ≥ rank p
          have hmin : ∀ (k' : Fin c_i1.comp.arity), (u:ℕ) < k' → (k':ℕ) < (ψ parent_p).val →
              (c_i1.comp.rank u : ℕ) ≤ (c_i1.comp.rank k' : ℕ) := by
            intro k' h1 h2
            have hc_i1_pr' : c_i1.comp.arity = pr.slice.length := hc_i1_arity.trans hns_len
            have hk'_len : (k':ℕ) < pr.slice.length := by rw [← hc_i1_pr']; exact k'.isLt
            have hu_len : u.val < pr.slice.length := hu_raw_mem
            have h1' : u.val < (k':ℕ) := h1
            have hfloor := prune_slice_rank_ge_between_slots ps hdisj_ps (c_i.rank p : ℕ)
              J (2*(parent_p:ℕ)+1) hJ hq21 (by omega) hne_rcq hB_win
              (k':ℕ) hk'_len (by rw [← hu_sigma]; omega) (by rw [← hψq_sigma]; omega)
            have hpr_le : ((prune ps).slice[u.val]'hu_len).r
                ≤ ((prune ps).slice[(k':ℕ)]'hk'_len).r :=
              Nat.le_trans hu_raw_r hfloor
            -- order iso: pr-rank ≤ ⟹ comp-rank ≤
            have hcomp_u : (c_i1.comp.rank u : ℕ) = (ns.get ⟨u.val, hu_ns⟩).r := h_rank_def
            have hcomp_k' : (c_i1.comp.rank k' : ℕ) =
                (ns.get ⟨(k':ℕ), (by rw [← hc_i1_arity]; exact k'.isLt)⟩).r := by
              have hpos : 0 < (normalize (prune (step nba ms_i.comp (w i))).slice).length :=
                htrans i ms_i
              have h := macroTransitionMS_rank_eq_r nba ms_i (w i) hpos k'
              simp only [List.get_eq_getElem] at h
              convert h using 2 <;> rfl
            have hiso := normalize_rank_le_iff pr.slice u.val (k':ℕ) hu_len hk'_len h_inj
            rw [hcomp_u, hcomp_k']
            exact hiso.mp hpr_le
          -- (η) the boundary-parent fact
          have hpar_u : c_i1.comp.parent u = some (ψ parent_p) :=
            parent_eq_some c_i1.comp hu_lt_ψq
              (by have := h_ψ_rank parent_p hq_k; omega)
              hmin
          -- (θ) the profile argument
          have h_chain_q : profileLEk k (rankProfile c_i1.comp (ψ parent_p))
              (rankProfile c_i parent_p) :=
            cross_component_profileLEk_chain c_i c_i1.comp ψ
              (fun j => (c_i.rank j : ℕ) < k) h_ψ_rank h_ψ_parent h_parent_stays
              k parent_p hq_k
          -- every element of a rank profile is ≤ its last element
          have h_elems_le : ∀ {poolSize : ℕ} (c : Component Q poolSize) (i : Fin c.arity),
              ∀ x ∈ rankProfile c i, x ≤ (c.rank i : ℕ) := by
            intro _ps c i x hx
            have hpair := rankProfile_strictly_increasing c i
            have hlast := rankProfile_last c i
            have hxl := pairwise_lt_le_getLast hpair x hx
            rw [hlast] at hxl
            simpa using hxl
          -- both chains are all-<k
          have hψq_rank_le : (c_i1.comp.rank (ψ parent_p) : ℕ) ≤ (c_i.rank parent_p : ℕ) :=
            h_ψ_rank parent_p hq_k
          have hX_all_lt : ∀ x ∈ rankProfile c_i1.comp (ψ parent_p), x < k := by
            intro x hx
            have h1 := h_elems_le c_i1.comp (ψ parent_p) x hx
            omega
          have hY_all_lt : ∀ x ∈ rankProfile c_i parent_p, x < k := by
            intro x hx
            have h1 := h_elems_le c_i parent_p x hx
            omega
          -- k-cut identifications: the chains are all-<k, so their k-cuts are
          -- the chains themselves; the appended ≥k boundary ranks are included
          have hkcX : kcut k (rankProfile c_i1.comp (ψ parent_p))
              = rankProfile c_i1.comp (ψ parent_p) := kcut_of_all_lt hX_all_lt
          have hkcY : kcut k (rankProfile c_i parent_p)
              = rankProfile c_i parent_p := kcut_of_all_lt hY_all_lt
          have hkc_chain : profileLT (rankProfile c_i1.comp (ψ parent_p))
              (rankProfile c_i parent_p) ∨
              rankProfile c_i1.comp (ψ parent_p) = rankProfile c_i parent_p := by
            have h2' := h_chain_q
            simp only [profileLEk, hkcX, hkcY] at h2'
            exact h2'
          simp only [profileLEk]
          rw [rankProfile_cons_parent c_i1.comp hpar_u,
            kcut_append_boundary hX_all_lt h_rank_u_ge,
            kcut_append_boundary hY_all_lt h_ge]
          exact profileLT_append_boundaries hX_all_lt hY_all_lt h_rank_u_ge h_ge
            hkc_chain h_rank_u_le
        · -- Case B: rank q ≥ k
          have hq_ge : k ≤ (c_i.rank parent_p : ℕ) := by omega
          rcases chain_descent_lt_split c_i k parent_p hq_ge with
              ⟨t₀, child, ht₀_ge, ht₀_k, hexcl_t₀, hchild_ge, hchild_lt, hchild_par,
                hchild_k, hchild_chain⟩ | hall_ge
          · -- Regime (i): the first <k node t₀ on parent_p's chain
            -- (α) the σ-id of u (as in regime (ii), from RC(p) at 2p+1)
            have hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s) :=
              step_pairwise_disjoint nba c_i (w i)
            -- (β) t₀'s RC-entry survives with rank = rank t₀ (rank t₀ < k ≤ domRank)
            have hq21 : 2*(t₀:ℕ)+1 < (step nba c_i (w i)).length := by
              obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
                (step_getElem?_rightChild nba c_i (w i) t₀)
              exact hbound
            obtain ⟨ψt0_idx, hψt0_len, hψt0_s, hψt0_r⟩ :=
              rc_survives_position_exact nba c_i (w i) k t₀ hdom_ps ht₀_k
            have hrct0_s : ((step nba c_i (w i))[2*(t₀:ℕ)+1]'hq21).s
                = rightChild nba c_i t₀ (w i) := by
              obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
                (step_getElem?_rightChild nba c_i (w i) t₀)
              have hEq : ((step nba c_i (w i))[2*(t₀:ℕ)+1]'hq21 : PreEntry Q) =
                  ((step nba c_i (w i))[2*(t₀:ℕ)+1]'hbound : PreEntry Q) := rfl
              rw [hEq, hget]
            have hne_rct0 : ((step nba c_i (w i))[2*(t₀:ℕ)+1]'hq21).s.Nonempty := by
              rw [hrct0_s, ← hψt0_s]
              exact prune_keeps_nonempty ps _
                (List.get_mem _ _)
            have hψt0_sigma : (ψ t₀).val =
                ((ps.take (2*(t₀:ℕ)+1)).filter (·.s.Nonempty)).length := by
              have hval : (ψ t₀).val =
                  (rc_survives_position nba c_i (w i) k t₀ hdom_ps ht₀_k).choose := by
                unfold ψ; rw [dif_pos ht₀_k]
              have hch := rc_survives_position nba c_i (w i) k t₀ hdom_ps ht₀_k
              have hchoose_eq : hch.choose =
                  ((ps.take (2*(t₀:ℕ)+1)).filter (·.s.Nonempty)).length :=
                prune_slice_slot_eq_filter_count ps hdisj_ps (2*(t₀:ℕ)+1) hq21 hne_rct0
                  hch.choose hch.choose_spec.choose
                  ((hch.choose_spec.choose_spec.1).trans hrct0_s.symm)
              rw [hval, hchoose_eq]
            -- (γ) position order: u < ψ t₀ (strict, since p < t₀)
            have h_p_lt_t0 : (p:ℕ) < (t₀:ℕ) :=
              Nat.lt_of_lt_of_le (parent_right_of c_i hpar_eq) ht₀_ge
            have hu_lt_ψt0 : u.val < (ψ t₀).val := by
              rw [hu_sigma, hψt0_sigma]
              exact filter_nonempty_position_lt ps J (2*(t₀:ℕ)+1)
                hJ hq21 (by omega) hJne
            have hu_lt_ψt0' : (u:ℕ) < (ψ t₀ : ℕ) := hu_lt_ψt0
            -- (δ) exclusion: no position z' ∈ (p, t₀) has rank < k.
            -- Proof: such z' classifies (rank < k < domRank ⟹ its RC-entry
            -- survives at ψ z' with σ = count(z'), and u < σ(z') < ψt0 —
            -- contradicting the parent-minimality of u toward ψ t₀).
            have hexcl : ∀ z' : Fin c_i.arity, (p:ℕ) < (z':ℕ) → (z':ℕ) < (t₀:ℕ) →
                ¬ (c_i.rank z' : ℕ) < k := by
              intro z' hz'₁ hz'₂ hz'_lt_k
              -- ψ z' is a survivor slot with rank = rank z' < k
              have hz21 : 2*(z':ℕ)+1 < (step nba c_i (w i)).length := by
                obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
                  (step_getElem?_rightChild nba c_i (w i) z')
                exact hbound
              have hrcz'_s : ((step nba c_i (w i))[2*(z':ℕ)+1]'hz21).s
                  = rightChild nba c_i z' (w i) := by
                obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
                  (step_getElem?_rightChild nba c_i (w i) z')
                have hEq : ((step nba c_i (w i))[2*(z':ℕ)+1]'hz21 : PreEntry Q) =
                    ((step nba c_i (w i))[2*(z':ℕ)+1]'hbound : PreEntry Q) := rfl
                rw [hEq, hget]
              have hrj0'' : ((step nba c_i (w i))[2*(z':ℕ)+1]'hz21).r
                  = (c_i.rank z' : ℕ) := by
                obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
                  (step_getElem?_rightChild nba c_i (w i) z')
                have hfull : ((step nba c_i (w i))[2*(z':ℕ)+1]'hz21 : PreEntry Q) =
                    ((step nba c_i (w i))[2*(z':ℕ)+1]'hbound : PreEntry Q) := rfl
                rw [hfull, hget]
              have hne_rcz' : ((step nba c_i (w i))[2*(z':ℕ)+1]'hz21).s.Nonempty := by
                rw [hrcz'_s]
                have hdom_lt : ((step nba c_i (w i))[2*(z':ℕ)+1]'hz21).r
                    < (prune ps).domRank := by
                  rw [hrj0'']; exact Nat.lt_of_lt_of_le hz'_lt_k hdom_ps
                show (⟨rightChild nba c_i z' (w i), (c_i.rank z' : ℕ)⟩ :
                      PreEntry Q).s.Nonempty
                have hmem_z : ((step nba c_i (w i))[2*(z':ℕ)+1]'hz21) ∈ ps :=
                  List.getElem_mem hz21
                have hne' := nonempty_of_rank_lt_domRank ps
                  ((step nba c_i (w i))[2*(z':ℕ)+1]'hz21) hmem_z hdom_lt
                rw [hrcz'_s] at hne'
                exact hne'
              have hψz'_sigma : (ψ z').val =
                  ((ps.take (2*(z':ℕ)+1)).filter (·.s.Nonempty)).length := by
                have hval : (ψ z').val =
                    (rc_survives_position nba c_i (w i) k z' hdom_ps hz'_lt_k).choose := by
                  unfold ψ; rw [dif_pos hz'_lt_k]
                have hch := rc_survives_position nba c_i (w i) k z' hdom_ps hz'_lt_k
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
              -- with c_i.rank m = rank z' < k; slot-injection gives ψ m = ψ z',
              -- σ-order then pins m ∈ (p, t₀), and hexcl_t₀/parent_interval/
              -- hq_k exclude every subcase — contradicting rank m < k.
              have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < (step nba c_i (w i)).length →
                  ((ps.take j₁).filter (·.s.Nonempty)).length ≤
                    ((ps.take j₂).filter (·.s.Nonempty)).length := by
                intro j₁ j₂ hle _
                have htake : ps.take j₁ = (ps.take j₂).take j₁ := by
                  rw [List.take_take, Nat.min_eq_left hle]
                calc ((ps.take j₁).filter (·.s.Nonempty)).length
                    = (((ps.take j₂).take j₁).filter (·.s.Nonempty)).length := by rw [htake]
                  _ ≤ ((ps.take j₂).filter (·.s.Nonempty)).length :=
                    List.Sublist.length_le (List.Sublist.filter _ (List.take_sublist j₁ (ps.take j₂)))
              have hψz'_lt_ψt0 : (ψ z' : ℕ) < (ψ t₀ : ℕ) := by
                rw [hψz'_sigma, hψt0_sigma]
                exact filter_nonempty_position_lt ps (2*(z':ℕ)+1) (2*(t₀:ℕ)+1)
                  hz21 hq21 (by omega) hne_rcz'
              -- the ψ z' slot's rank is < k (via h_ψ_r_exact)
              have hψz'_pr_lt : (pr.slice[(ψ z').val]'(h_ψ_pr_lt z' hz'_lt_k)).r
                  = (c_i.rank z' : ℕ) := h_ψ_r_exact z' hz'_lt_k
              rcases h_classify (ψ z').val
                (h_ψ_pr_lt z' hz'_lt_k) (by rw [hψz'_pr_lt]; exact hz'_lt_k)
                with ⟨m, hm_rk⟩ | hfresh
              · have hm_lt_k : (c_i.rank m : ℕ) < k := by
                  rw [← hm_rk, hψz'_pr_lt]; exact hz'_lt_k
                have h_psi_m_pr : (pr.slice[(ψ m).val]'(h_ψ_pr_lt m hm_lt_k)).r
                  = (c_i.rank m : ℕ) := h_ψ_r_exact m hm_lt_k
                have h_psi_m_eq : (ψ m : ℕ) = (ψ z' : ℕ) := by
                  by_contra hne_km
                  exact h_inj (ψ m).val (ψ z').val (h_ψ_pr_lt m hm_lt_k)
                    (h_ψ_pr_lt z' hz'_lt_k) hne_km
                    (by rw [h_psi_m_pr, hm_rk])
                -- helper: the RC(m) entry is nonempty (rank m < k ≤ domRank)
                have hmne : ∀ (hm21 : 2*(m:ℕ)+1 < (step nba c_i (w i)).length),
                    ((step nba c_i (w i))[2*(m:ℕ)+1]'hm21).s.Nonempty := by
                  intro hm21
                  have hrcm_s : ((step nba c_i (w i))[2*(m:ℕ)+1]'hm21).s
                      = rightChild nba c_i m (w i) := by
                    obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
                      (step_getElem?_rightChild nba c_i (w i) m)
                    have hEq : ((step nba c_i (w i))[2*(m:ℕ)+1]'hm21 : PreEntry Q) =
                        ((step nba c_i (w i))[2*(m:ℕ)+1]'hbound : PreEntry Q) := rfl
                    rw [hEq, hget]
                  rw [hrcm_s]
                  have hrk_m : ((step nba c_i (w i))[2*(m:ℕ)+1]'hm21).r
                      = (c_i.rank m : ℕ) := by
                    obtain ⟨hbound2, hget2⟩ := List.getElem?_eq_some_iff.mp
                      (step_getElem?_rightChild nba c_i (w i) m)
                    have hEq : ((step nba c_i (w i))[2*(m:ℕ)+1]'hm21 : PreEntry Q) =
                        ((step nba c_i (w i))[2*(m:ℕ)+1]'hbound2 : PreEntry Q) := rfl
                    rw [hEq, hget2]
                  have hmem_m : ((step nba c_i (w i))[2*(m:ℕ)+1]'hm21) ∈ ps :=
                    List.getElem_mem hm21
                  have hne_m := nonempty_of_rank_lt_domRank ps
                    ((step nba c_i (w i))[2*(m:ℕ)+1]'hm21) hmem_m
                    (by rw [hrk_m]; exact hm_lt_k.trans_le hdom_ps)
                  rw [hrcm_s] at hne_m
                  exact hne_m
                have hψm_sigma : (ψ m).val =
                    ((ps.take (2*(m:ℕ)+1)).filter (·.s.Nonempty)).length := by
                  obtain ⟨hbound_m, hget_m⟩ := List.getElem?_eq_some_iff.mp
                    (step_getElem?_rightChild nba c_i (w i) m)
                  have hmrc_s : ((step nba c_i (w i))[2*(m:ℕ)+1]'(by omega)).s
                      = rightChild nba c_i m (w i) := by
                    have hEq : ((step nba c_i (w i))[2*(m:ℕ)+1]'(by omega) : PreEntry Q) =
                        ((step nba c_i (w i))[2*(m:ℕ)+1]'hbound_m : PreEntry Q) := rfl
                    rw [hEq, hget_m]
                  have hmne_rc : ((step nba c_i (w i))[2*(m:ℕ)+1]'(by omega)).s.Nonempty := by
                    rw [hmrc_s]
                    have hrk_m : ((step nba c_i (w i))[2*(m:ℕ)+1]'(by omega)).r
                        = (c_i.rank m : ℕ) := by
                      obtain ⟨hbound2, hget2⟩ := List.getElem?_eq_some_iff.mp
                        (step_getElem?_rightChild nba c_i (w i) m)
                      have hEq : ((step nba c_i (w i))[2*(m:ℕ)+1]'(by omega) : PreEntry Q) =
                          ((step nba c_i (w i))[2*(m:ℕ)+1]'hbound2 : PreEntry Q) := rfl
                      rw [hEq, hget2]
                    have hmem_m : ((step nba c_i (w i))[2*(m:ℕ)+1]'(by omega)) ∈ ps :=
                      List.getElem_mem (by omega)
                    have hne_m := nonempty_of_rank_lt_domRank ps
                      ((step nba c_i (w i))[2*(m:ℕ)+1]'(by omega)) hmem_m
                      (by rw [hrk_m]; exact hm_lt_k.trans_le hdom_ps)
                    rw [hmrc_s] at hne_m
                    exact hne_m
                  have hch_m := rc_survives_position nba c_i (w i) k m hdom_ps hm_lt_k
                  have hchoose_m : hch_m.choose =
                      ((ps.take (2*(m:ℕ)+1)).filter (·.s.Nonempty)).length :=
                    prune_slice_slot_eq_filter_count ps hdisj_ps (2*(m:ℕ)+1)
                      (by obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
                            (step_getElem?_rightChild nba c_i (w i) m)
                          exact hbound) hmne_rc
                      hch_m.choose hch_m.choose_spec.choose
                      ((hch_m.choose_spec.choose_spec.1).trans hmrc_s.symm)
                  have hval_m : (ψ m).val = hch_m.choose := by
                    show (ψ m).val = hch_m.choose
                    unfold ψ; rw [dif_pos hm_lt_k]
                  rw [hval_m, hchoose_m]
                have hψm_lt_ψt0 : (ψ m : ℕ) < (ψ t₀ : ℕ) := by rw [h_psi_m_eq]; exact hψz'_lt_ψt0
                have hu_lt_ψm : u.val < (ψ m : ℕ) := by rw [h_psi_m_eq]; exact huz'_lt
                -- m < t₀: if m ≥ t₀ then σ(2t₀+1) ≤ σ(2m+1) = ψ m < ψ t₀ — contra
                have h_m_lt_t0 : (m : ℕ) < (t₀ : ℕ) := by
                  by_contra hge
                  have hm21 : 2*(m:ℕ)+1 < (step nba c_i (w i)).length := by
                    obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
                      (step_getElem?_rightChild nba c_i (w i) m)
                    exact hbound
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
                  have hq := hq_k
                  omega
                rcases Nat.lt_or_ge (m : ℕ) (parent_p : ℕ) with hmlt | hmge
                · have h_rk_p_le_m := parent_interval c_i hpar_eq
                    (k := m) (by omega) (by omega)
                  -- hm_rk is about the ψ z' slot; h_psi_m_pr is about the ψ m
                  -- slot; slot-injection (h_psi_m_eq) identifies them.
                  have hrk_p_le_m : (c_i.rank p : ℕ) ≤ (c_i.rank m : ℕ) :=
                    h_rk_p_le_m
                  have hpr_m : pr.slice[(ψ m).val].r = (c_i.rank m : ℕ) :=
                    h_psi_m_pr
                  omega
                · have hexcl' := hexcl_t₀ m (by omega) (by omega)
                  omega
              · -- fresh: the slot's value equals the old name
                -- c_i.rank z' < poolSize — contradicts hfresh
                have hfresh' : poolSize ≤ (pr.slice[(ψ z').val]'
                    (h_ψ_pr_lt z' hz'_lt_k)).r := hfresh
                omega
            -- (ε) final assembly: both k-cuts decompose at t₀ / ψ t₀; the <k
            -- prefixes correspond (cross-component chain), and the boundary
            -- crux b ≤ rank child comes from the RC(child)-slot witness (its
            -- survivor, or the absorber of its empty entry).
            have h_elems_le : ∀ {poolSize : ℕ} (c : Component Q poolSize)
                (i : Fin c.arity), ∀ x ∈ rankProfile c i, x ≤ (c.rank i : ℕ) := by
              intro _ps c i x hx
              have hpair := rankProfile_strictly_increasing c i
              have hlast := rankProfile_last c i
              have hxl := pairwise_lt_le_getLast hpair x hx
              rw [hlast] at hxl
              simpa using hxl
            have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
                ((ps.take j₁).filter (·.s.Nonempty)).length ≤
                  ((ps.take j₂).filter (·.s.Nonempty)).length := by
              intro j₁ j₂ hle _
              have htake : ps.take j₁ = (ps.take j₂).take j₁ := by
                rw [List.take_take, Nat.min_eq_left hle]
              calc ((ps.take j₁).filter (·.s.Nonempty)).length
                  = (((ps.take j₂).take j₁).filter (·.s.Nonempty)).length := by rw [htake]
                _ ≤ ((ps.take j₂).filter (·.s.Nonempty)).length :=
                  List.Sublist.length_le (List.Sublist.filter _
                    (List.take_sublist j₁ (ps.take j₂)))
            -- ψ j (for rank j < k) is the σ-position of the RC(j) survivor
            have hψ_sigma : ∀ j : Fin c_i.arity, (c_i.rank j : ℕ) < k →
                (ψ j : ℕ) = ((ps.take (2*(j:ℕ)+1)).filter (·.s.Nonempty)).length := by
              intro j hjk
              have hj21 : 2*(j:ℕ)+1 < ps.length := by
                obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
                  (step_getElem?_rightChild nba c_i (w i) j)
                exact hbound
              have hrcj_s : (ps[2*(j:ℕ)+1]'hj21).s = rightChild nba c_i j (w i) := by
                obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
                  (step_getElem?_rightChild nba c_i (w i) j)
                have hEq : (ps[2*(j:ℕ)+1]'hj21 : PreEntry Q) =
                    (ps[2*(j:ℕ)+1]'hbound : PreEntry Q) := rfl
                rw [hEq, hget]
              have hne_rcj : (ps[2*(j:ℕ)+1]'hj21).s.Nonempty := by
                have hmem_j : (ps[2*(j:ℕ)+1]'hj21) ∈ ps := List.getElem_mem hj21
                have hrj_r : (ps[2*(j:ℕ)+1]'hj21).r = (c_i.rank j : ℕ) := by
                  obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
                    (step_getElem?_rightChild nba c_i (w i) j)
                  have hEq : (ps[2*(j:ℕ)+1]'hj21 : PreEntry Q) =
                      (ps[2*(j:ℕ)+1]'hbound : PreEntry Q) := rfl
                  rw [hEq, hget]
                have hne' := nonempty_of_rank_lt_domRank ps
                  (ps[2*(j:ℕ)+1]'hj21) hmem_j
                  (by rw [hrj_r]; exact hjk.trans_le hdom_ps)
                exact hne'
              have hval : (ψ j).val =
                  (rc_survives_position nba c_i (w i) k j hdom_ps hjk).choose := by
                show (ψ j).val =
                  (rc_survives_position nba c_i (w i) k j hdom_ps hjk).choose
                unfold ψ; rw [dif_pos hjk]
              have hch := rc_survives_position nba c_i (w i) k j hdom_ps hjk
              have hchoose_eq : hch.choose =
                  ((ps.take (2*(j:ℕ)+1)).filter (·.s.Nonempty)).length :=
                prune_slice_slot_eq_filter_count ps hdisj_ps (2*(j:ℕ)+1) hj21 hne_rcj
                  hch.choose hch.choose_spec.choose
                  ((hch.choose_spec.choose_spec.1).trans hrcj_s.symm)
              rw [hval, hchoose_eq]
            -- witness-slot extractor (as in regime (ii)): a surviving pr-entry
            -- with the set of a nonempty entry at index i, with σ(i) ∈ [u.val, W),
            -- yields a slot z with u ≤ z < W and rank z ≤ e'.r
            have hpin : ∀ (i : ℕ) (hi : i < ps.length) (hne_i : (ps[i]'hi).s.Nonempty)
                (hu_le : u.val ≤ ((ps.take i).filter (·.s.Nonempty)).length)
                (W : ℕ) (hW : ((ps.take i).filter (·.s.Nonempty)).length < W)
                (e' : PreEntry Q), e' ∈ (prune ps).slice → e'.s = (ps[i]'hi).s →
                ∃ z : Fin c_i1.comp.arity, (u:ℕ) ≤ (z:ℕ) ∧ (z:ℕ) < W ∧
                  (c_i1.comp.rank z : ℕ) ≤ e'.r := by
              intro i hi hne_i hu_le W hW e' he'mem he's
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
              have hz_arity : m < c_i1.comp.arity := by rw [hc_i1_pr]; exact ha
              have hrk : (c_i1.comp.rank (⟨m, hz_arity⟩ : Fin c_i1.comp.arity) : ℕ)
                  = ((normalize pr.slice)[m]'(by rw [normalize_length pr.slice]; exact ha)).r :=
                h_c1_rank_ns (⟨m, hz_arity⟩ : Fin c_i1.comp.arity)
              refine ⟨⟨m, hz_arity⟩, ?_, ?_, ?_⟩
              · show u.val ≤ m
                rw [ha_count]; exact hu_le
              · show m < W
                rw [ha_count]; exact hW
              · rw [hrk]
                calc ((normalize pr.slice)[m]'(by rw [normalize_length pr.slice]; exact ha)).r
                    ≤ ((prune ps).slice[m]'ha).r := hNS
                  _ = e'.r := by rw [hme'2]
            -- (ζ) c₁-side exclusion: every slot in (u, ψ t₀) has rank ≥ k
            have hexcl_c1 : ∀ j' : Fin c_i1.comp.arity, (u:ℕ) < (j':ℕ) →
                (j':ℕ) < (ψ t₀ : ℕ) → k ≤ (c_i1.comp.rank j' : ℕ) := by
              intro j' huj' hj't₀
              by_contra hlt_k
              have hj'len : j'.val < pr.slice.length := by
                have h1 : c_i1.comp.arity = pr.slice.length := hc_i1_pr
                have h2 := j'.isLt
                omega
              have huj'r : u.val < j'.val := huj'
              have hprj'_lt : pr.slice[j'].r < k := by
                by_contra hge
                have h₁ : k ≤ pr.slice[j'].r := by omega
                -- the seam floor: k <= c_i.arity (h_ge : k <= rank p < arity);
                -- the old names are dense (hsurj) — replaces the hfrozen count
                have h_arity_ge : k ≤ c_i.arity := by
                  have hpe := macroStateSeq_poolSize_eq_arity nba ms0 w htrans i hi1
                  have hlt : (c_i.rank p : ℕ) < c_i.arity := by
                    rw [hpe]; exact (c_i.rank p).isLt
                  omega
                have h₂ := ns_rank_ge_k_of_pruned_ge_poolSize nba c_i (w i) k hdom_ps
                  h_arity_ge hsurj j'.val hj'len (Or.inl h₁)
                have h₂' : k ≤ ((normalize pr.slice)[j'.val]'
                    (by rw [normalize_length pr.slice]; exact hj'len)).r := h₂
                have h₃ : (c_i1.comp.rank j' : ℕ)
                    = ((normalize pr.slice)[j'.val]'(by rw [normalize_length pr.slice]; exact hj'len)).r :=
                  h_c1_rank_ns j'
                omega
              rcases h_classify j'.val hj'len hprj'_lt with ⟨m, hm_rk⟩ | hfresh
              · have hm_lt_k : (c_i.rank m : ℕ) < k := by
                  rw [← hm_rk]; exact hprj'_lt
                have hj'eq : j'.val = (ψ m : ℕ) := by
                  by_contra hne
                  exact h_inj j'.val (ψ m : ℕ) hj'len (h_ψ_pr_lt m hm_lt_k) hne
                    (by
                      have hψr : (pr.slice[(ψ m : ℕ)]'(h_ψ_pr_lt m hm_lt_k)).r
                          = (c_i.rank m : ℕ) := h_ψ_r_exact m hm_lt_k
                      rw [hψr, hm_rk])
                have hm21 : 2*(m:ℕ)+1 < ps.length := by
                  obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
                    (step_getElem?_rightChild nba c_i (w i) m)
                  exact hbound
                have hp_lt_m : (p:ℕ) < (m:ℕ) := by
                  by_contra hle
                  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
                  · exfalso
                    have hσ := hcount_mono (2*(m:ℕ)+1) J (by omega) hJ
                    rw [← hu_sigma, ← hψ_sigma m hm_lt_k, ← hj'eq] at hσ
                    omega
                  · exfalso
                    have hmp : m = p := Fin.eq_of_val_eq heq
                    rw [hmp] at hm_lt_k
                    omega
                have hm_lt_t0 : (m:ℕ) < (t₀:ℕ) := by
                  by_contra hge
                  have hσ := hcount_mono (2*(t₀:ℕ)+1) (2*(m:ℕ)+1) (by omega) hm21
                  rw [← hψt0_sigma, ← hψ_sigma m hm_lt_k, ← hj'eq] at hσ
                  omega
                exact absurd hm_lt_k (hexcl m hp_lt_m hm_lt_t0)
              · -- fresh: the slot's value >= poolSize; the seam helper gives
                -- ns[j'].r >= k, contradicting hlt_k
                have h_arity_ge : k ≤ c_i.arity := by
                  have hpe := macroStateSeq_poolSize_eq_arity nba ms0 w htrans i hi1
                  have hlt : (c_i.rank p : ℕ) < c_i.arity := by
                    rw [hpe]; exact (c_i.rank p).isLt
                  omega
                have h₂ := ns_rank_ge_k_of_pruned_ge_poolSize nba c_i (w i) k hdom_ps
                  h_arity_ge hsurj j'.val hj'len (Or.inr hfresh)
                have h₂' : k ≤ ((normalize pr.slice)[j'.val]'
                    (by rw [normalize_length pr.slice]; exact hj'len)).r := h₂
                have h₃ : (c_i1.comp.rank j' : ℕ)
                    = ((normalize pr.slice)[j'.val]'(by rw [normalize_length pr.slice]; exact hj'len)).r :=
                  h_c1_rank_ns j'
                omega
            -- (η) old side: parent_p's chain down to t₀; child lies on the chain
            obtain ⟨tail₀, hsplit₀, htail₀_k⟩ :=
              chain_split_of_bounded_candidate c_i k parent_p t₀ hq_ge ht₀_k ht₀_ge
                hexcl_t₀
            obtain ⟨rest₀, hchain_child⟩ := hchild_chain
            have hrp_child : rankProfile c_i child
                = rankProfile c_i t₀ ++ [(c_i.rank child : ℕ)] :=
              rankProfile_cons_parent c_i hchild_par
            have hA0_lt : ∀ x ∈ rankProfile c_i t₀, x < k := by
              intro x hx
              have h1 := h_elems_le c_i t₀ x hx
              omega
            have hcut_old : kcut k (rankProfile c_i parent_p ++ [(c_i.rank p : ℕ)])
                = rankProfile c_i t₀ ++ [(c_i.rank child : ℕ)] := by
              have h1 : rankProfile c_i parent_p ++ [(c_i.rank p : ℕ)]
                  = rankProfile c_i t₀ ++
                      ((c_i.rank child : ℕ) :: (rest₀ ++ [(c_i.rank p : ℕ)])) := by
                rw [hchain_child, hrp_child]
                simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [h1]
              exact kcut_append_ge_cons (rest₀ ++ [(c_i.rank p : ℕ)]) hA0_lt hchild_k
            -- (θ) new side: chain split of rp c₁ u at ψ t₀ (with the head bound)
            have hc1_t0_lt : (c_i1.comp.rank (ψ t₀) : ℕ) < k := by
              have h1 := h_ψ_rank t₀ ht₀_k
              omega
            obtain ⟨b, tailN, hsplitN, hb_k, htailN_k, hhead_bound⟩ :=
              chain_split_head_le c_i1.comp k u (ψ t₀) h_rank_u_ge hc1_t0_lt hu_lt_ψt0'
                hexcl_c1
            have hA1_lt : ∀ x ∈ rankProfile c_i1.comp (ψ t₀), x < k := by
              intro x hx
              have h1 := h_elems_le c_i1.comp (ψ t₀) x hx
              omega
            have hcut_new : kcut k (rankProfile c_i1.comp u)
                = rankProfile c_i1.comp (ψ t₀) ++ [b] := by
              rw [hsplitN]
              exact kcut_append_ge_cons tailN hA1_lt hb_k
            -- (ι) the <k prefixes correspond (cross-component chain at t₀)
            have h_chain_t0 : profileLEk k (rankProfile c_i1.comp (ψ t₀))
                (rankProfile c_i t₀) :=
              cross_component_profileLEk_chain c_i c_i1.comp ψ
                (fun j => (c_i.rank j : ℕ) < k) h_ψ_rank h_ψ_parent h_parent_stays
                k t₀ ht₀_k
            have hkcX : kcut k (rankProfile c_i1.comp (ψ t₀))
                = rankProfile c_i1.comp (ψ t₀) := kcut_of_all_lt hA1_lt
            have hkcY : kcut k (rankProfile c_i t₀) = rankProfile c_i t₀ :=
              kcut_of_all_lt hA0_lt
            have hkc_chain : profileLT (rankProfile c_i1.comp (ψ t₀))
                (rankProfile c_i t₀) ∨
                rankProfile c_i1.comp (ψ t₀) = rankProfile c_i t₀ := by
              have h2' := h_chain_t0
              simp only [profileLEk, hkcX, hkcY] at h2'
              exact h2'
            -- (κ) the boundary crux: b ≤ rank child, via the survivor slot of
            -- the RC(child) step entry (its own survivor if nonempty, else the
            -- nearest absorber to its left, per prune_absorb_empty_rank_le)
            have hp_lt_pp : (p:ℕ) < (parent_p:ℕ) := parent_right_of c_i hpar_eq
            have hp_lt_child : (p:ℕ) < (child:ℕ) := by omega
            have hc21 : 2*(child:ℕ)+1 < ps.length := by
              obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
                (step_getElem?_rightChild nba c_i (w i) child)
              exact hbound
            have hrc_child_s : (ps[2*(child:ℕ)+1]'hc21).s
                = rightChild nba c_i child (w i) := by
              obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
                (step_getElem?_rightChild nba c_i (w i) child)
              have hEq : (ps[2*(child:ℕ)+1]'hc21 : PreEntry Q) =
                  (ps[2*(child:ℕ)+1]'hbound : PreEntry Q) := rfl
              rw [hEq, hget]
            have hrj_child : (ps[2*(child:ℕ)+1]'hc21).r = (c_i.rank child : ℕ) := by
              obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
                (step_getElem?_rightChild nba c_i (w i) child)
              have hEq : (ps[2*(child:ℕ)+1]'hc21 : PreEntry Q) =
                  (ps[2*(child:ℕ)+1]'hbound : PreEntry Q) := rfl
              rw [hEq, hget]
            have hmem_child : (ps[2*(child:ℕ)+1]'hc21) ∈ ps := List.getElem_mem hc21
            have hcrux : b ≤ (c_i.rank child : ℕ) := by
              by_cases hne_rcc : (ps[2*(child:ℕ)+1]'hc21).s.Nonempty
              · -- RC(child) survives on its own
                obtain ⟨e', he'mem, he's, he'r⟩ :=
                  nonempty_entry_survives_prune_rank_le ps
                    (ps[2*(child:ℕ)+1]'hc21) hmem_child hne_rcc
                have hσlt : ((ps.take (2*(child:ℕ)+1)).filter (·.s.Nonempty)).length
                    < (ψ t₀ : ℕ) := by
                  rw [hψt0_sigma]
                  exact filter_nonempty_position_lt ps (2*(child:ℕ)+1) (2*(t₀:ℕ)+1)
                    hc21 hq21 (by omega) hne_rcc
                obtain ⟨z, hzu, hzlt, hzle⟩ := hpin (2*(child:ℕ)+1) hc21 hne_rcc
                  (by rw [hu_sigma]
                      exact hcount_mono J (2*(child:ℕ)+1) (by omega) hc21)
                  (ψ t₀ : ℕ) hσlt e' he'mem he's
                rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
                · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
                  omega
                · -- z = u: b ≤ c₁.rank u = c₁.rank z ≤ e'.r ≤ rank child
                  have hzeq' : z = u := Fin.ext hzeq.symm
                  rw [hzeq'] at hzle
                  have hb_u : b ≤ (c_i1.comp.rank u : ℕ) := by
                    have h1 := h_elems_le c_i1.comp u b (by rw [hsplitN]; simp)
                    exact h1
                  omega
              · classical
                -- RC(child) is empty: absorbed into the nearest survivor to
                -- its left (Nat.find absorber, regime (ii) idiom)
                have hP_vac : ∀ i' : ℕ, 2*(child:ℕ)+1 ≤ i' → i' < 2*(child:ℕ)+1 →
                    ∀ x, ps[i']? = some x → ¬ x.s.Nonempty :=
                  fun i' hn hi' x hx => absurd hi' (by omega)
                have hex_p : ∃ n : ℕ, ∀ i' : ℕ, n ≤ i' → i' < 2*(child:ℕ)+1 →
                    ∀ x, ps[i']? = some x → ¬ x.s.Nonempty :=
                  ⟨2*(child:ℕ)+1, hP_vac⟩
                have hfind_spec : ∀ i' : ℕ, Nat.find hex_p ≤ i' →
                    i' < 2*(child:ℕ)+1 →
                    ∀ x, ps[i']? = some x → ¬ x.s.Nonempty :=
                  Nat.find_spec hex_p
                have hfind_le : Nat.find hex_p ≤ 2*(child:ℕ)+1 :=
                  Nat.find_min' hex_p hP_vac
                have hfind_gt : J < Nat.find hex_p := by
                  by_contra hle
                  have hle' : Nat.find hex_p ≤ J := by omega
                  have hspec :=
                    hfind_spec J hle' (by omega)
                  exact hspec _ (List.getElem?_eq_getElem hJ) hJne
                let iM := Nat.find hex_p - 1
                have hiM_N : iM < 2*(child:ℕ)+1 := by omega
                have hiM_ge : J ≤ iM := by omega
                have hiM_len : iM < ps.length := by omega
                have hiM_some : ∃ x, ps[iM]? = some x ∧ x.s.Nonempty := by
                  classical
                  by_contra hempty2
                  push_neg at hempty2
                  have hpm : ∀ i' : ℕ, iM ≤ i' → i' < 2*(child:ℕ)+1 →
                      ∀ x, ps[i']? = some x → ¬ x.s.Nonempty := by
                    intro i' hi1 hi2 x hx
                    rcases Nat.lt_or_ge i' (Nat.find hex_p) with hlt | hge
                    · have hii : i' = iM := by omega
                      subst hii
                      intro hne
                      exact hne.ne_empty (hempty2 x hx)
                    · exact hfind_spec i' hge hi2 x hx
                  have hle' : iM < Nat.find hex_p := by omega
                  have hnot := Nat.find_min hex_p hle' hpm
                  omega
                obtain ⟨x, hx_some, hxs⟩ := hiM_some
                have hx_get : ps[iM]'hiM_len = x := by
                  have h1 : ps[iM]? = some (ps[iM]'hiM_len) :=
                    List.getElem?_eq_getElem hiM_len
                  rw [h1] at hx_some
                  exact (Option.some.inj hx_some)
                have hxs_get : (ps[iM]'hiM_len).s.Nonempty := by rw [hx_get]; exact hxs
                obtain ⟨e', he'mem, he's, he'r⟩ :=
                  prune_absorb_empty_rank_le ps iM (2*(child:ℕ)+1) x
                    (ps[2*(child:ℕ)+1]'hc21)
                    (hx_get ▸ List.getElem?_eq_getElem hiM_len)
                    (List.getElem?_eq_getElem hc21)
                    (by omega)
                    (fun i' hi1 hi2 x' hx' => by
                      exact hfind_spec i' (by omega) hi2 x' hx')
                    hxs hne_rcc
                -- σ(iM) bounds: u.val ≤ σ(iM) < ψ t₀ (strict step at iM)
                have hσltM : ((ps.take iM).filter (·.s.Nonempty)).length
                    < (ψ t₀ : ℕ) := by
                  rw [hψt0_sigma]
                  have h1 := filter_nonempty_position_lt ps iM (iM+1) hiM_len
                    (by omega) (by omega) hxs_get
                  have h2 := hcount_mono (iM+1) (2*(t₀:ℕ)+1) (by omega) hq21
                  omega
                obtain ⟨z, hzu, hzlt, hzle⟩ := hpin iM hiM_len hxs_get
                  (by rw [hu_sigma]
                      exact hcount_mono J iM (by omega) hiM_len)
                  (ψ t₀ : ℕ) hσltM e' he'mem (he's.trans (by rw [hx_get]))
                rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
                · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
                  omega
                · have hzeq' : z = u := Fin.ext hzeq.symm
                  rw [hzeq'] at hzle
                  have hb_u : b ≤ (c_i1.comp.rank u : ℕ) := by
                    have h1 := h_elems_le c_i1.comp u b (by rw [hsplitN]; simp)
                    exact h1
                  omega
            -- (λ) finish: compare the decomposed k-cuts
            simp only [profileLEk]
            rw [hcut_new, hcut_old]
            exact profileLT_append_boundaries hA1_lt hA0_lt hb_k hchild_k hkc_chain
              hcrux
          · -- Regime (ii): parent_p's chain is all ≥ k — the old k-cut is a singleton
            have hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s) :=
              step_pairwise_disjoint nba c_i (w i)
            have hp_lt_q : (p:ℕ) < (parent_p:ℕ) := parent_right_of c_i hpar_eq
            obtain ⟨r₀, tR, j₀, hrp_old, hj₀_ge, hr₀_eq, hbound_old⟩ :=
              rankProfile_head_le c_i parent_p
            obtain ⟨h₁, tN, j₁N, hrp_new, hj₁N, hj₁N_eq, hbound_new⟩ :=
              rankProfile_head_le c_i1.comp u
            have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < (step nba c_i (w i)).length →
                ((ps.take j₁).filter (·.s.Nonempty)).length ≤
                  ((ps.take j₂).filter (·.s.Nonempty)).length := by
              intro j₁ j₂ hle _
              have htake : ps.take j₁ = (ps.take j₂).take j₁ := by
                rw [List.take_take, Nat.min_eq_left hle]
              calc ((ps.take j₁).filter (·.s.Nonempty)).length
                  = (((ps.take j₂).take j₁).filter (·.s.Nonempty)).length := by rw [htake]
                _ ≤ ((ps.take j₂).filter (·.s.Nonempty)).length :=
                  List.Sublist.length_le (List.Sublist.filter _ (List.take_sublist j₁ (ps.take j₂)))
            have hpin : ∀ (i : ℕ) (hi : i < ps.length) (hne_i : (ps[i]'hi).s.Nonempty)
                (hu_le : u.val ≤ ((ps.take i).filter (·.s.Nonempty)).length)
                (e' : PreEntry Q), e' ∈ (prune ps).slice → e'.s = (ps[i]'hi).s →
                ∃ z : Fin c_i1.comp.arity, (u : ℕ) ≤ (z : ℕ) ∧
                  (c_i1.comp.rank z : ℕ) ≤ e'.r := by
              intro i hi hne_i hu_le e' he'mem he's
              obtain ⟨a, ha, ha_s, ha_count⟩ := prune_slice_getElem_of_nonempty ps i hi hne_i
              obtain ⟨m, hm, hme'⟩ := List.mem_iff_getElem.mp he'mem
              have hsame : ((prune ps).slice[m]'hm).s = ((prune ps).slice[a]'ha).s := by
                rw [hme', he's, ha_s]
              have hma : m = a := prune_slice_set_injective ps hdisj_ps m a hm ha hsame
              subst hma
              have hme'2 : ((prune ps).slice[m]'ha) = e' := hme'
              have hNS : ((normalize pr.slice)[m]'(by rw [normalize_length pr.slice]; exact ha)).r
                  ≤ ((prune ps).slice[m]'ha).r := normalize_dense_rank_le pr.slice m ha h_inj
              have hz_arity : m < c_i1.comp.arity := by rw [hc_i1_pr]; exact ha
              have hrk : (c_i1.comp.rank (⟨m, hz_arity⟩ : Fin c_i1.comp.arity) : ℕ)
                  = ((normalize pr.slice)[m]'(by rw [normalize_length pr.slice]; exact ha)).r :=
                h_c1_rank_ns (⟨m, hz_arity⟩ : Fin c_i1.comp.arity)
              refine ⟨⟨m, hz_arity⟩, ?_, ?_⟩
              · show u.val ≤ m
                rw [ha_count]
                exact hu_le
              · rw [hrk]
                calc ((normalize pr.slice)[m]'(by rw [normalize_length pr.slice]; exact ha)).r
                    ≤ ((prune ps).slice[m]'ha).r := hNS
                  _ = e'.r := by rw [hme'2]
            have hj021 : 2*(j₀:ℕ)+1 < (step nba c_i (w i)).length := by
              obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
                (step_getElem?_rightChild nba c_i (w i) j₀)
              exact hbound
            have hrc_j0 : ((step nba c_i (w i))[2*(j₀:ℕ)+1]'hj021)
                = ⟨rightChild nba c_i j₀ (w i), (c_i.rank j₀ : ℕ)⟩ := by
              obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
                (step_getElem?_rightChild nba c_i (w i) j₀)
              have hEq : ((step nba c_i (w i))[2*(j₀:ℕ)+1]'hj021 : PreEntry Q) =
                  ((step nba c_i (w i))[2*(j₀:ℕ)+1]'hbound : PreEntry Q) := rfl
              rw [hEq, hget]
            have h₁_le : h₁ ≤ r₀ := by
              by_cases hne_j0 : ((step nba c_i (w i))[2*(j₀:ℕ)+1]'hj021).s.Nonempty
              · have hmem_j0 : ((step nba c_i (w i))[2*(j₀:ℕ)+1]'hj021) ∈ ps := by
                  rw [hrc_j0]; exact rightChild_rank_is_original nba c_i j₀ (w i)
                obtain ⟨e', he'mem, he's, he'r⟩ :=
                  nonempty_entry_survives_prune_rank_le ps
                    ((step nba c_i (w i))[2*(j₀:ℕ)+1]'hj021) hmem_j0 hne_j0
                -- restate he's in the ps-entry form via hrc_j0
                have he's' : e'.s = (ps[2*(j₀:ℕ)+1]'hj021).s := by
                  rw [he's, hrc_j0]
                obtain ⟨z, hzu, hzle⟩ := hpin (2*(j₀:ℕ)+1) hj021 hne_j0
                  (by rw [hu_sigma]; exact hcount_mono J (2*(j₀:ℕ)+1) (by omega) hj021)
                  e' he'mem he's'
                have hb := hbound_new z hzu
                have hrj0 : ((step nba c_i (w i))[2*(j₀:ℕ)+1]'hj021).r
                    = (c_i.rank j₀ : ℕ) := by rw [hrc_j0]
                omega
              · classical
                -- Predicate: all positions in [n, 2j₀+1) carry empty entries (Option form,
                -- so no getElem-proof obligations inside statements).
                have hP_vac : ∀ i' : ℕ, 2*(j₀:ℕ)+1 ≤ i' → i' < 2*(j₀:ℕ)+1 →
                    ∀ x, ps[i']? = some x → ¬ x.s.Nonempty :=
                  fun i' hn hi' x hx => absurd hi' (by omega)
                have hex_p : ∃ n : ℕ, ∀ i' : ℕ, n ≤ i' → i' < 2*(j₀:ℕ)+1 →
                    ∀ x, ps[i']? = some x → ¬ x.s.Nonempty :=
                  ⟨2*(j₀:ℕ)+1, hP_vac⟩
                have hfind_spec : ∀ i' : ℕ, Nat.find hex_p ≤ i' → i' < 2*(j₀:ℕ)+1 →
                    ∀ x, ps[i']? = some x → ¬ x.s.Nonempty :=
                  Nat.find_spec hex_p
                have hfind_le : Nat.find hex_p ≤ 2*(j₀:ℕ)+1 :=
                  Nat.find_min' hex_p hP_vac
                -- J < find: position J (in the window, since J ≤ 2p+1 < 2j₀+1) is nonempty.
                have hfind_gt : J < Nat.find hex_p := by
                  by_contra hle
                  have hle' : Nat.find hex_p ≤ J := by omega
                  have hspec :=
                    hfind_spec J hle' (by omega)
                  exact hspec _ (List.getElem?_eq_getElem hJ) hJne
                -- iM := find - 1: the nearest survivor left of 2j₀+1 (≥ 2p+1).
                let iM := Nat.find hex_p - 1
                have hiM_N : iM < 2*(j₀:ℕ)+1 := by omega
                have hiM_ge : J ≤ iM := by omega
                have hiM_len_of : iM < ps.length := by
                  have h1 : iM < 2*(j₀:ℕ)+1 := hiM_N
                  have h2 : 2*(j₀:ℕ)+1 < ps.length := hj021
                  omega
                -- entry at iM is nonempty; everything in (iM, 2j₀+1) is empty.
                have hiM_some : ∃ x, ps[iM]? = some x ∧ x.s.Nonempty ∧
                    (iM < ps.length) := by
                  classical
                  by_contra hempty2
                  push_neg at hempty2
                  have hiM_len : iM < ps.length := by omega
                  -- p (find-1) holds, contradicting minimality of the find
                  have hpm : ∀ i' : ℕ, iM ≤ i' → i' < 2*(j₀:ℕ)+1 →
                      ∀ x, ps[i']? = some x → ¬ x.s.Nonempty := by
                    intro i' hi1 hi2 x hx
                    rcases Nat.lt_or_ge i' (Nat.find hex_p) with hlt | hge
                    · have hii : i' = iM := by omega
                      subst hii
                      intro hne
                      have hbound := hempty2 x hx hne
                      omega
                    · exact hfind_spec i' hge hi2 x hx
                  have hle' : iM < Nat.find hex_p := by omega
                  have hnot := Nat.find_min hex_p hle' hpm
                  omega
                obtain ⟨x, hx_some, hxs, hiM_len⟩ := hiM_some
                -- the entry at position iM is exactly `x` (getElem form)
                have hx_get : ps[iM]'hiM_len = x := by
                  have h1 : ps[iM]? = some (ps[iM]'hiM_len) :=
                    List.getElem?_eq_getElem hiM_len
                  rw [h1] at hx_some
                  exact (Option.some.inj hx_some)
                have hxs_get : (ps[iM]'hiM_len).s.Nonempty := by rw [hx_get]; exact hxs
                obtain ⟨e', he'mem, he's, he'r⟩ :=
                  prune_absorb_empty_rank_le ps iM (2*(j₀:ℕ)+1) x
                    ((step nba c_i (w i))[2*(j₀:ℕ)+1]'hj021)
                    (hx_get ▸ List.getElem?_eq_getElem hiM_len)
                    (List.getElem?_eq_getElem hj021)
                    (by omega)
                    (fun i' hi1 hi2 x' hx' => by
                      exact hfind_spec i' (by omega) hi2 x' hx')
                    hxs hne_j0
                obtain ⟨z, hzu, hzle⟩ := hpin iM hiM_len (by rw [hx_get]; exact hxs)
                  (by rw [hu_sigma]; exact hcount_mono J iM (by omega) hiM_len)
                  e' he'mem (he's.trans (by rw [hx_get]))
                have hb := hbound_new z hzu
                have hrj0 : ((step nba c_i (w i))[2*(j₀:ℕ)+1]'hj021).r
                    = (c_i.rank j₀ : ℕ) := by rw [hrc_j0]
                omega
            have hall_p : ∀ x ∈ (rankProfile c_i parent_p ++ [(c_i.rank p : ℕ)]), k ≤ x := by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hall_ge x hx
              · rw [List.mem_singleton] at hx
                subst hx
                exact h_ge
            have hL_old : (rankProfile c_i parent_p ++ [(c_i.rank p : ℕ)])
                = r₀ :: (tR ++ [(c_i.rank p : ℕ)]) := by rw [hrp_old, List.cons_append]
            have hcut_old : kcut k (rankProfile c_i parent_p ++ [(c_i.rank p : ℕ)]) = [r₀] := by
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
  rw [reducedSucc_eq_leftChild_union_rightChild] at hp_reduced
  rw [Set.mem_union] at hp_reduced
  rcases hp_reduced with h_left | h_right
  · -- Left-child case: ρ(i+1) ∈ leftChild(c_i, p, w_i)
    -- Left-child case: ρ(i+1) ∈ leftChild(c_i, p, w_i).
    -- The LC entry ⟨leftChild, poolSize+p⟩ is in ps (leftChild_rank_is_fresh),
    -- nonempty (ρ(i+1) witness), survives prune with rank ≤ poolSize+p.
    -- Its slice rank is ≥ k: if consolidated down, it's green → ≥ domRank ≥ k.
    have h_lc_mem : ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ ∈ ps :=
      leftChild_rank_is_fresh nba c_i p (w i)
    have h_lc_nonempty : (leftChild nba c_i p (w i)).Nonempty := ⟨ρ (i+1), h_left⟩
    obtain ⟨e_lc, h_lc_surv_mem, h_lc_surv_s, h_lc_surv_le⟩ :=
      nonempty_entry_survives_prune_rank_le ps
        ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ h_lc_mem h_lc_nonempty
    -- Set up the LC position in c_i1
    obtain ⟨u_lc_raw, hu_lc_mem, hu_lc_eq⟩ := List.mem_iff_getElem.mp h_lc_surv_mem
    have hu_lc_s : (pr.slice[u_lc_raw]'hu_lc_mem).s = leftChild nba c_i p (w i) := by
      rw [hu_lc_eq, h_lc_surv_s]
    have hu_lc_r : (pr.slice[u_lc_raw]'hu_lc_mem).r ≤ poolSize + (p : ℕ) := by
      rw [hu_lc_eq]; exact h_lc_surv_le
    have hu_lc_ns : u_lc_raw < ns.length := hns_len ▸ hu_lc_mem
    have hu_lc_ns_s : (ns[u_lc_raw]'hu_lc_ns).s = leftChild nba c_i p (w i) := by
      rw [normalize_get_s pr.slice u_lc_raw hu_lc_mem]; exact hu_lc_s
    have hu_lc_ns_r_le : (ns[u_lc_raw]'hu_lc_ns).r ≤ poolSize + (p : ℕ) := by
      have h1 := normalize_dense_rank_le pr.slice u_lc_raw hu_lc_mem h_inj
      exact Nat.le_trans h1 hu_lc_r
    have hu_lc_c_i1 : u_lc_raw < c_i1.comp.arity := by rw [hc_i1_arity]; exact hu_lc_ns
    let u_lc : Fin c_i1.comp.arity := ⟨u_lc_raw, hu_lc_c_i1⟩
    have h_c_i1_sets_lc : c_i1.comp.sets u_lc = leftChild nba c_i p (w i) := by
      have hsets : c_i1.comp.sets u_lc = (ns.get u_lc).s := rfl
      have hu_get : (ns.get u_lc).s = (ns[u_lc_raw]'hu_lc_ns).s := rfl
      rw [hsets, hu_get, hu_lc_ns_s]
    have h_rho_in_c_i1_lc : ρ (i+1) ∈ c_i1.comp.sets u_lc := by
      rw [h_c_i1_sets_lc]; exact h_left
    have hidx_i1_lc : c_i1.comp.idxOf (ρ (i+1)) = some u_lc := by
      have h : ∃ j : Fin c_i1.comp.arity, ρ (i+1) ∈ c_i1.comp.sets j := ⟨u_lc, h_rho_in_c_i1_lc⟩
      show (if h : ∃ j : Fin c_i1.comp.arity, ρ (i+1) ∈ c_i1.comp.sets j
            then some (Classical.choose h) else none) = some u_lc
      rw [dif_pos h]
      apply congrArg
      exact c_i1.comp.idxOf_unique (Classical.choose_spec h) h_rho_in_c_i1_lc
    have h_at_i1_lc : profileAt nba w haccept ms0 hinit htrans (i + 1) =
        rankProfile c_i1.comp u_lc := by
      have h_rc_i1 : ρ (i+1) ∈ c_i1.comp.Q_t := by
        rw [Component.Q_t, Set.mem_iUnion]; exact ⟨u_lc, h_rho_in_c_i1_lc⟩
      show rankProfileOf c_i1.comp (ρ (i+1)) h_rc_i1 = rankProfile c_i1.comp u_lc
      unfold rankProfileOf
      rw [hidx_i1_lc]
    rw [h_at_i1_lc]
    by_cases hp_rank : (c_i.rank p : ℕ) < k
    · -- rank p < k: R(p) is nonempty (rank p < k ≤ domRank), so L(p) and R(p)
      -- are ADJACENT survivors in pr.slice, with R(p) < L(p) in rank.
      -- Hence parent u_lc = u_rc, and the result follows from
      -- profileLEk_append_ge (LC rank ≥ k) + the ANC chain (u_rc ≤ p) + transitivity.
      have h_rc_entry_nonempty : (rightChild nba c_i p (w i)).Nonempty :=
        nonempty_of_rank_lt_domRank ps
          ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩
          (rightChild_rank_is_original nba c_i p (w i))
          (by simp; exact hp_rank.trans_le hdom_ps)
      obtain ⟨e_rc, h_rc_surv_mem, h_rc_surv_s, h_rc_surv_le⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩
          (rightChild_rank_is_original nba c_i p (w i)) h_rc_entry_nonempty
      obtain ⟨u_rc_raw, hu_rc_mem, hu_rc_eq⟩ := List.mem_iff_getElem.mp h_rc_surv_mem
      have hu_rc_s : (pr.slice[u_rc_raw]'hu_rc_mem).s = rightChild nba c_i p (w i) := by
        rw [hu_rc_eq, h_rc_surv_s]
      have hu_rc_ns : u_rc_raw < ns.length := hns_len ▸ hu_rc_mem
      have hu_rc_fin : u_rc_raw < c_i1.comp.arity := by
        rw [hc_i1_arity, hns_len]; exact hu_rc_mem
      -- ψ p = u_rc (set uniqueness; both positions carry the rightChild set)
      have h_ψ_to_u_rc : ψ p = ⟨u_rc_raw, hu_rc_fin⟩ := by
        unfold ψ
        rw [dif_pos hp_rank]
        have h_surv := rc_survives_position nba c_i (w i) k p hdom_ps hp_rank
        have h_choose_pr : h_surv.choose < pr.slice.length := h_surv.choose_spec.choose
        have h_ch_elem : ((prune ps).slice[h_surv.choose]'h_choose_pr).s =
            rightChild nba c_i p (w i) := h_surv.choose_spec.choose_spec.1
        have h_rc_elem : ((prune ps).slice[u_rc_raw]'hu_rc_mem).s =
            rightChild nba c_i p (w i) := hu_rc_s
        have h_same := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
          h_surv.choose u_rc_raw h_choose_pr hu_rc_mem (h_ch_elem.trans h_rc_elem.symm)
        exact Fin.ext h_same
      -- The ANC chain: rp c_i1 (ψ p) ≤ rp c_i p (helpers now in shared scope)
      have h_chain : profileLEk k (rankProfile c_i1.comp (ψ p)) (rankProfile c_i p) :=
        cross_component_profileLEk_chain c_i c_i1.comp ψ
          (fun j => (c_i.rank j : ℕ) < k) h_ψ_rank h_ψ_parent h_parent_stays
          k p hp_rank
      -- Adjacency: u_rc_raw = u_lc_raw + 1 (L(p) at ps-index 2p, R(p) at 2p+1)
      have hinj' := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
      have hp2 : 2*(p:ℕ) < ps.length := by rw [step_length nba c_i (w i)]; omega
      have hp21 : 2*(p:ℕ)+1 < ps.length := by rw [step_length nba c_i (w i)]; omega
      have h_ps_2p : (ps[2*(p:ℕ)]'hp2) = ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ := by
        obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_leftChild nba c_i (w i) p)
        exact hget
      have h_ps_2p1 : (ps[2*(p:ℕ)+1]'hp21) =
          ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ := by
        obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c_i (w i) p)
        exact hget
      have h_lc_ps_nonempty : (ps[2*(p:ℕ)]'hp2).s.Nonempty := by
        rw [h_ps_2p]; exact h_lc_nonempty
      have h_rc_ps_nonempty : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
        rw [h_ps_2p1]; exact h_rc_entry_nonempty
      obtain ⟨a_lc, ha_lc, ha_lc_s, ha_lc_eq⟩ :=
        prune_slice_getElem_of_nonempty ps (2*(p:ℕ)) hp2 h_lc_ps_nonempty
      obtain ⟨a_rc, ha_rc, ha_rc_s, ha_rc_eq⟩ :=
        prune_slice_getElem_of_nonempty ps (2*(p:ℕ)+1) hp21 h_rc_ps_nonempty
      have ha_lc_s' : ((prune ps).slice[a_lc]'ha_lc).s = leftChild nba c_i p (w i) := by
        rw [ha_lc_s, h_ps_2p]
      have ha_rc_s' : ((prune ps).slice[a_rc]'ha_rc).s = rightChild nba c_i p (w i) := by
        rw [ha_rc_s, h_ps_2p1]
      have h_alc_ulc : a_lc = u_lc_raw :=
        hinj' a_lc u_lc_raw ha_lc hu_lc_mem (ha_lc_s'.trans hu_lc_s.symm)
      have h_arc_urc : a_rc = u_rc_raw :=
        hinj' a_rc u_rc_raw ha_rc hu_rc_mem (ha_rc_s'.trans hu_rc_s.symm)
      have h_take : ps.take (2*(p:ℕ)+1) = ps.take (2*(p:ℕ)) ++ [ps[2*(p:ℕ)]'hp2] := by
        rw [List.take_succ,
          show (ps[2*(p:ℕ)]? = some (ps[2*(p:ℕ)]'hp2)) from List.getElem?_eq_getElem _]
        simp
      have h_count : ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length =
          ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length + 1 := by
        have h1 : (ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty) =
            ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)) ++
              ([ps[2*(p:ℕ)]'hp2].filter (·.s.Nonempty)) := by
          rw [h_take, List.filter_append]
        rw [h1, List.length_append]
        have h2 : ([ps[2*(p:ℕ)]'hp2].filter (·.s.Nonempty)).length = 1 := by
          have h_dec : decide ((ps[2*(p:ℕ)]'hp2).s.Nonempty) = true :=
            decide_eq_true_iff.mpr h_lc_ps_nonempty
          simp [h_dec]
        rw [h2]
      have h_positions : u_rc_raw = u_lc_raw + 1 := by
        rw [← h_arc_urc, ← h_alc_ulc, ha_rc_eq, ha_lc_eq, h_count]
      -- u_rc as Fin
      let u_rc : Fin c_i1.comp.arity := ⟨u_rc_raw, hu_rc_fin⟩
      -- Rank comparison in pr.slice: (pr.slice[u_rc]).r = c_i.rank p (exact, via
      -- rc_survives_position_exact + set uniqueness: ψ p, u_rc and the exact-index
      -- all carry the rightChild set, hence the same slice position)
      have h_pr_rc_r : ((prune ps).slice[u_rc_raw]'hu_rc_mem).r = (c_i.rank p : ℕ) := by
        obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
          rc_survives_position_exact nba c_i (w i) k p hdom_ps hp_rank
        have hinj2 := prune_slice_set_injective ps (step_pairwise_disjoint nba c_i (w i))
        have h_idx_eq : idx = u_rc_raw :=
          hinj2 idx u_rc_raw hidx hu_rc_mem (hidx_s.trans hu_rc_s.symm)
        subst h_idx_eq
        exact hidx_r
      -- Rank comparison, room-free: if the LC survivor kept its fresh rank,
      -- rank p < poolSize ≤ fresh; if it was consolidated down, its rank is
      -- green → ≥ domRank ≥ k > rank p (hp_rank).  No room hypothesis.
      have h_pr_cmp : ((prune ps).slice[u_rc_raw]'hu_rc_mem).r <
          ((prune ps).slice[u_lc_raw]'hu_lc_mem).r := by
        rw [h_pr_rc_r, hu_lc_eq]
        by_cases hcons : e_lc.r = poolSize + (p : ℕ)
        · rw [hcons]
          have : (c_i.rank p : ℕ) < poolSize := (c_i.rank p).isLt
          omega
        · have hunique : ∀ e' ∈ ps, e'.s = leftChild nba c_i p (w i) →
              e'.r = poolSize + (p : ℕ) := by
            intro e' he' hs'
            have hpw := step_pairwise_disjoint nba c_i (w i)
            obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he'
            obtain ⟨ilc, hilc, hgetlc⟩ := List.mem_iff_getElem.mp h_lc_mem
            have hget'' : List.get (step nba c_i (w i)) ⟨i', hi'⟩ = e' := by
              rw [List.get_eq_getElem]; exact hget'
            have hgetlc' : List.get (step nba c_i (w i)) ⟨ilc, hilc⟩ =
                ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ := by
              rw [List.get_eq_getElem]; exact hgetlc
            have h_idx_eq : i' = ilc := by
              by_contra hne_idx
              rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
              · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨ilc, hilc⟩ hlt
                rw [hget'', hgetlc'] at h_pair
                have h2 : Disjoint e'.s (leftChild nba c_i p (w i)) := h_pair
                have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
                rw [hs', Set.inter_self] at h_inter
                exact absurd h_inter h_lc_nonempty.ne_empty
              · have h_pair := List.pairwise_iff_get.mp hpw ⟨ilc, hilc⟩ ⟨i', hi'⟩ hgt
                rw [hgetlc', hget''] at h_pair
                have h2 : Disjoint (leftChild nba c_i p (w i)) e'.s := h_pair
                have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
                rw [hs', Set.inter_self] at h_inter
                exact absurd h_inter h_lc_nonempty.ne_empty
            subst h_idx_eq
            have h := hget'.symm.trans hgetlc
            rw [h]
          have h_in_empty : e_lc.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
            consolidated_lt_original_in_ranksAtEmpty ps
              ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ h_lc_mem h_lc_nonempty
              hunique e_lc.r ⟨e_lc, h_lc_surv_mem, h_lc_surv_s, rfl⟩ hcons
          have h_r_in_slice : e_lc.r ∈ (prune ps).slice.map (·.r) :=
            List.mem_map.mpr ⟨e_lc, h_lc_surv_mem, rfl⟩
          have h_green : e_lc.r ∈ (prune ps).green :=
            (green_iff_in_slice_and_ranksAtEmpty ps e_lc.r).mpr ⟨h_r_in_slice, h_in_empty⟩
          have hdom := domRank_le_of_green ps e_lc.r h_green
          omega
      -- ns rank comparison (order isomorphism)
      have h_ns_cmp : ((normalize pr.slice)[u_rc_raw]'(normalize_length pr.slice ▸ hu_rc_mem)).r <
          ((normalize pr.slice)[u_lc_raw]'(normalize_length pr.slice ▸ hu_lc_mem)).r :=
        (normalize_rank_lt_iff pr.slice u_rc_raw u_lc_raw hu_rc_mem hu_lc_mem h_inj).mp h_pr_cmp
      -- comp rank comparison
      have h_pos_h : 0 < (normalize (prune (step nba ms_i.comp (w i))).slice).length :=
        htrans i ms_i
      have h_comp_rc_r : (c_i1.comp.rank u_rc : ℕ) =
          (ns[u_rc_raw]'(normalize_length pr.slice ▸ hu_rc_mem)).r := by
        have h := macroTransitionMS_rank_eq_r nba ms_i (w i) h_pos_h u_rc
        convert h using 2 <;> rfl
      have h_comp_lc_r : (c_i1.comp.rank u_lc : ℕ) =
          (ns[u_lc_raw]'(normalize_length pr.slice ▸ hu_lc_mem)).r := by
        have h := macroTransitionMS_rank_eq_r nba ms_i (w i) h_pos_h u_lc
        convert h using 2 <;> rfl
      have h_comp_cmp : c_i1.comp.rank u_rc < c_i1.comp.rank u_lc := by
        rw [Fin.lt_def, h_comp_rc_r, h_comp_lc_r]; exact h_ns_cmp
      -- Minimality is trivial: no position strictly between u_lc and u_lc+1
      have hmin : ∀ (k' : Fin c_i1.comp.arity), (u_lc : ℕ) < k' → (k' : ℕ) < u_rc →
          c_i1.comp.rank u_lc ≤ c_i1.comp.rank k' := by
        intro k' h1 h2
        have h1' : u_lc_raw < (k' : ℕ) := h1
        have h2' : (k' : ℕ) < u_rc_raw := h2
        have : (k' : ℕ) = u_lc_raw + 1 := by omega
        omega
      -- parent u_lc = u_rc
      have h_par_eq : c_i1.comp.parent u_lc = some u_rc :=
        parent_eq_some c_i1.comp (by show u_lc_raw < u_rc_raw; omega) h_comp_cmp hmin
      -- rp u_lc = rp u_rc ++ [rank u_lc]
      have h_rp_eq : rankProfile c_i1.comp u_lc =
          rankProfile c_i1.comp u_rc ++ [(c_i1.comp.rank u_lc : ℕ)] :=
        rankProfile_cons_parent c_i1.comp h_par_eq
      -- The appended element: ≥ k keeps the cut (append_ge); < k lengthens
      -- it (the visit case, append_lt) — no floor hypothesis needed.
      have h_app : profileLEk k (rankProfile c_i1.comp u_rc ++ [(c_i1.comp.rank u_lc : ℕ)])
          (rankProfile c_i1.comp u_rc) := by
        rcases Nat.lt_or_ge (c_i1.comp.rank u_lc : ℕ) k with hlt_lc | hge_lc
        · exact profileLEk_append_lt hlt_lc
        · exact profileLEk_append_ge hge_lc
      rw [h_ψ_to_u_rc] at h_chain
      rw [h_rp_eq]
      exact profileLEk_trans k h_app h_chain
    · -- rank p ≥ k (left-child seam): reduce to the generalized ≥k survivor
      -- lemma h_gek.  If RC(p) is nonempty, u_lc sits just left of the
      -- RC(p) survivor u_rc, so within-component monotonicity gives
      -- rp u_lc ⊴ rp u_rc and the lemma at u_rc finishes.  If RC(p) is
      -- empty, the LC survivor absorbs the empty RC(p) entry (rank p), so
      -- pr[u_lc].r ≤ rank p and the lemma applies to u_lc at J = 2p.
      have h_ge : k ≤ (c_i.rank p : ℕ) := Nat.not_lt.mp hp_rank
      have hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s) :=
        step_pairwise_disjoint nba c_i (w i)
      have hp2 : 2*(p:ℕ) < ps.length := by rw [step_length nba c_i (w i)]; omega
      have hp21 : 2*(p:ℕ)+1 < ps.length := by rw [step_length nba c_i (w i)]; omega
      have h_ps_2p : (ps[2*(p:ℕ)]'hp2)
          = ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ := by
        obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp
          (step_getElem?_leftChild nba c_i (w i) p)
        exact hget
      have h_ps_2p1 : (ps[2*(p:ℕ)+1]'hp21)
          = ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ := by
        obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp
          (step_getElem?_rightChild nba c_i (w i) p)
        exact hget
      have hl_s : (ps[2*(p:ℕ)]'hp2).s = leftChild nba c_i p (w i) := by
        rw [h_ps_2p]
      have h_lc_ps_nonempty : (ps[2*(p:ℕ)]'hp2).s.Nonempty := by
        rw [h_ps_2p]; exact h_lc_nonempty
      have h_lc_σ : u_lc_raw = ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length :=
        prune_slice_slot_eq_filter_count ps hdisj_ps (2*(p:ℕ)) hp2 h_lc_ps_nonempty
          u_lc_raw hu_lc_mem (hu_lc_s.trans hl_s.symm)
      by_cases hrc_ne : (rightChild nba c_i p (w i)).Nonempty
      · -- RC(p) nonempty: rp u_lc ⊴ rp u_rc (within-component monotonicity)
        -- and the ≥k lemma at the RC(p) survivor u_rc.
        have h_rc_ps_nonempty : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
          rw [h_ps_2p1]; exact hrc_ne
        have hrc_s : (ps[2*(p:ℕ)+1]'hp21).s = rightChild nba c_i p (w i) := by
          obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
            (step_getElem?_rightChild nba c_i (w i) p)
          have hEq : (ps[2*(p:ℕ)+1]'hp21 : PreEntry Q) =
              (ps[2*(p:ℕ)+1]'hbound : PreEntry Q) := rfl
          rw [hEq, hget]
        obtain ⟨e_rc, h_rc_surv_mem, h_rc_surv_s, h_rc_surv_le⟩ :=
          nonempty_entry_survives_prune_rank_le ps
            ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩
            (rightChild_rank_is_original nba c_i p (w i)) hrc_ne
        obtain ⟨u_rc_raw, hu_rc_mem, hu_rc_eq⟩ := List.mem_iff_getElem.mp h_rc_surv_mem
        have hu_rc_s : (pr.slice[u_rc_raw]'hu_rc_mem).s
            = rightChild nba c_i p (w i) := by
          rw [hu_rc_eq, h_rc_surv_s]
        have hu_rc_ns : u_rc_raw < ns.length := hns_len ▸ hu_rc_mem
        have hu_rc_fin : u_rc_raw < c_i1.comp.arity := by
          rw [hc_i1_arity, hns_len]; exact hu_rc_mem
        have hu_rc_σ : u_rc_raw = ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length :=
          prune_slice_slot_eq_filter_count ps hdisj_ps (2*(p:ℕ)+1) hp21
            h_rc_ps_nonempty u_rc_raw hu_rc_mem (hu_rc_s.trans hrc_s.symm)
        have hu_rc_r : (pr.slice[u_rc_raw]'hu_rc_mem).r ≤ (c_i.rank p : ℕ) := by
          rw [hu_rc_eq]; exact h_rc_surv_le
        have h_rank_u_rc_ge : k ≤ (c_i1.comp.rank (⟨u_rc_raw, hu_rc_fin⟩ :
            Fin c_i1.comp.arity) : ℕ) := by
          have h_rank_def_rc : (c_i1.comp.rank (⟨u_rc_raw, hu_rc_fin⟩ :
              Fin c_i1.comp.arity) : ℕ) = (ns.get ⟨u_rc_raw, hu_rc_ns⟩).r :=
            h_c1_rank_ns ⟨u_rc_raw, hu_rc_fin⟩
          rw [h_rank_def_rc]
          have h_arity_ge : k ≤ c_i.arity := by
            have hpe := macroStateSeq_poolSize_eq_arity nba ms0 w htrans i hi1
            have hlt : (c_i.rank p : ℕ) < c_i.arity := by
              rw [hpe]; exact (c_i.rank p).isLt
            omega
          have h_ns := prune_survivor_rank_ge nba c_i (w i) k hdom_ps
            h_arity_ge hsurj
            ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩
            (rightChild_rank_is_original nba c_i p (w i)) hrc_ne h_ge
            u_rc_raw hu_rc_mem hu_rc_s
          simp only [List.get_eq_getElem] at h_ns ⊢
          exact h_ns
        -- adjacency: u_rc_raw = u_lc_raw + 1 (L(p) at 2p, R(p) at 2p+1)
        have hinj' := prune_slice_set_injective ps hdisj_ps
        obtain ⟨a_lc, ha_lc, ha_lc_s, ha_lc_eq⟩ :=
          prune_slice_getElem_of_nonempty ps (2*(p:ℕ)) hp2 h_lc_ps_nonempty
        obtain ⟨a_rc, ha_rc, ha_rc_s, ha_rc_eq⟩ :=
          prune_slice_getElem_of_nonempty ps (2*(p:ℕ)+1) hp21 h_rc_ps_nonempty
        have ha_lc_s' : ((prune ps).slice[a_lc]'ha_lc).s
            = leftChild nba c_i p (w i) := by
          rw [ha_lc_s, h_ps_2p]
        have ha_rc_s' : ((prune ps).slice[a_rc]'ha_rc).s
            = rightChild nba c_i p (w i) := by
          rw [ha_rc_s, h_ps_2p1]
        have h_alc_ulc : a_lc = u_lc_raw :=
          hinj' a_lc u_lc_raw ha_lc hu_lc_mem (ha_lc_s'.trans hu_lc_s.symm)
        have h_arc_urc : a_rc = u_rc_raw :=
          hinj' a_rc u_rc_raw ha_rc hu_rc_mem (ha_rc_s'.trans hu_rc_s.symm)
        have h_take : ps.take (2*(p:ℕ)+1) = ps.take (2*(p:ℕ)) ++ [ps[2*(p:ℕ)]'hp2] := by
          rw [List.take_add_one,
            show (ps[2*(p:ℕ)]? = some (ps[2*(p:ℕ)]'hp2)) from List.getElem?_eq_getElem _]
          simp
        have h_count : ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length =
            ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length + 1 := by
          have h1 : (ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty) =
              ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)) ++
                ([ps[2*(p:ℕ)]'hp2].filter (·.s.Nonempty)) := by
            rw [h_take, List.filter_append]
          rw [h1, List.length_append]
          have h2 : ([ps[2*(p:ℕ)]'hp2].filter (·.s.Nonempty)).length = 1 := by
            have h_dec : decide ((ps[2*(p:ℕ)]'hp2).s.Nonempty) = true :=
              decide_eq_true_iff.mpr h_lc_ps_nonempty
            simp [h_dec]
          rw [h2]
        have h_adj : u_rc_raw = u_lc_raw + 1 := by
          rw [← h_arc_urc, ← h_alc_ulc, ha_rc_eq, ha_lc_eq, h_count]
        -- within-component monotonicity: rp u_lc ⊴ rp u_rc
        have h_qt_lc : ρ (i+1) ∈ c_i1.comp.Q_t := by
          rw [Component.Q_t, Set.mem_iUnion]; exact ⟨u_lc, h_rho_in_c_i1_lc⟩
        obtain ⟨q_rc, hq_rc⟩ := hrc_ne
        have h_sets_rc : c_i1.comp.sets (⟨u_rc_raw, hu_rc_fin⟩ : Fin c_i1.comp.arity)
            = rightChild nba c_i p (w i) := by
          have hsets : c_i1.comp.sets (⟨u_rc_raw, hu_rc_fin⟩ : Fin c_i1.comp.arity)
              = (ns.get (⟨u_rc_raw, hu_rc_fin⟩ : Fin c_i1.comp.arity)).s := rfl
          have hu_get : (ns.get (⟨u_rc_raw, hu_rc_fin⟩ : Fin c_i1.comp.arity)).s
              = (ns[u_rc_raw]'hu_rc_ns).s := rfl
          rw [hsets, hu_get, normalize_get_s pr.slice u_rc_raw hu_rc_mem]; exact hu_rc_s
        have h_qt_rc : q_rc ∈ c_i1.comp.Q_t := by
          rw [Component.Q_t, Set.mem_iUnion]
          exact ⟨⟨u_rc_raw, hu_rc_fin⟩, by rw [h_sets_rc]; exact hq_rc⟩
        have h_mono := profile_monotone c_i1.comp k h_qt_rc h_qt_lc
          (⟨u_rc_raw, hu_rc_fin⟩ : Fin c_i1.comp.arity)
          (by rw [h_sets_rc]; exact hq_rc)
          u_lc h_rho_in_c_i1_lc (by show u_lc_raw ≤ u_rc_raw; omega)
        have h_rp_lc : rankProfileOf c_i1.comp (ρ (i+1)) h_qt_lc
            = rankProfile c_i1.comp u_lc := h_at_i1_lc
        have h_rp_rc : rankProfileOf c_i1.comp q_rc h_qt_rc
            = rankProfile c_i1.comp (⟨u_rc_raw, hu_rc_fin⟩ : Fin c_i1.comp.arity) := by
          unfold rankProfileOf
          have hidx : c_i1.comp.idxOf q_rc
              = some (⟨u_rc_raw, hu_rc_fin⟩ : Fin c_i1.comp.arity) := by
            have h : ∃ j : Fin c_i1.comp.arity, q_rc ∈ c_i1.comp.sets j :=
              ⟨⟨u_rc_raw, hu_rc_fin⟩, by rw [h_sets_rc]; exact hq_rc⟩
            show (if h : ∃ j : Fin c_i1.comp.arity, q_rc ∈ c_i1.comp.sets j
                  then some (Classical.choose h) else none)
                = some (⟨u_rc_raw, hu_rc_fin⟩ : Fin c_i1.comp.arity)
            rw [dif_pos h]; apply congrArg
            exact c_i1.comp.idxOf_unique (Classical.choose_spec h)
              (by rw [h_sets_rc]; exact hq_rc)
          rw [hidx]
        rw [h_rp_lc, h_rp_rc] at h_mono
        have h_gek_rc := h_gek (⟨u_rc_raw, hu_rc_fin⟩ : Fin c_i1.comp.arity)
          (2*(p:ℕ)+1) h_ge hu_rc_mem hu_rc_σ hp21 h_rc_ps_nonempty
          (by omega) (by omega) hu_rc_r h_rank_u_rc_ge
        exact profileLEk_trans k h_mono h_gek_rc
      · -- RC(p) empty: the LC survivor absorbs the empty RC(p) entry
        -- (rank p), so pr[u_lc].r ≤ rank p and the ≥k lemma applies to
        -- u_lc directly at J = 2p.
        have he_empty : ¬ (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
          rw [h_ps_2p1]; exact hrc_ne
        obtain ⟨e', he'mem, he's, he'r⟩ :=
          prune_absorb_empty_rank_le ps (2*(p:ℕ)) (2*(p:ℕ)+1)
            ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩
            ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩
            (h_ps_2p ▸ List.getElem?_eq_getElem hp2)
            (h_ps_2p1 ▸ List.getElem?_eq_getElem hp21)
            (by omega)
            (fun i' hi1 hi2 x hx => absurd hi2 (by omega))
            (by rw [← h_ps_2p]; exact h_lc_ps_nonempty)
            (by rw [← h_ps_2p1]; exact he_empty)
        obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
        have hws : ((prune ps).slice[w']'hw).s = leftChild nba c_i p (w i) := by
          rw [hw_eq, he's]
        have hww : w' = u_lc_raw :=
          prune_slice_set_injective ps hdisj_ps w' u_lc_raw hw hu_lc_mem
            (hws.trans hu_lc_s.symm)
        have hw_eq' : ((prune ps).slice[u_lc_raw]'hu_lc_mem) = e' := by
          subst hww
          exact hw_eq
        have hpr_ulc_le : (pr.slice[u_lc_raw]'hu_lc_mem).r ≤ (c_i.rank p : ℕ) := by
          calc (pr.slice[u_lc_raw]'hu_lc_mem).r = e'.r := by rw [hw_eq']
            _ ≤ (c_i.rank p : ℕ) := he'r
        -- The LC survivor absorbed the empty RC(p) entry: its value
        -- (≤ rank p < poolSize) is not fresh → consolidated → green →
        -- ≥ domRank ≥ k.  The seam helper (with k ≤ arity from h_ge and the
        -- live-component poolSize = arity fact) lifts it to the dense rank.
        have h_ns_u_ge : k ≤ (ns[u_lc_raw]'hu_lc_ns).r := by
          have h_arity_ge : k ≤ c_i.arity := by
            have hpe := macroStateSeq_poolSize_eq_arity nba ms0 w htrans i hi1
            have hlt : (c_i.rank p : ℕ) < c_i.arity := by
              rw [hpe]; exact (c_i.rank p).isLt
            omega
          have h_pr_ge : k ≤ (pr.slice[u_lc_raw]'hu_lc_mem).r := by
            have h_lt_orig : e'.r ≠ poolSize + (p : ℕ) := by
              have he'r' : e'.r ≤ (c_i.rank p : ℕ) := he'r
              have hrlt : (c_i.rank p : ℕ) < poolSize := (c_i.rank p).isLt
              omega
            have hunique : ∀ e₀ ∈ ps, e₀.s = leftChild nba c_i p (w i) →
                e₀.r = poolSize + (p : ℕ) := by
              intro e₀ he₀ hs₀
              have hpw := step_pairwise_disjoint nba c_i (w i)
              obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he₀
              obtain ⟨ilc, hilc, hgetlc⟩ := List.mem_iff_getElem.mp h_lc_mem
              have hget'' : List.get (step nba c_i (w i)) ⟨i', hi'⟩ = e₀ := by
                rw [List.get_eq_getElem]; exact hget'
              have hgetlc' : List.get (step nba c_i (w i)) ⟨ilc, hilc⟩ =
                  ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ := by
                rw [List.get_eq_getElem]; exact hgetlc
              have h_idx_eq : i' = ilc := by
                by_contra hne_idx
                rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
                · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨ilc, hilc⟩ hlt
                  rw [hget'', hgetlc'] at h_pair
                  have h2 : Disjoint e₀.s (leftChild nba c_i p (w i)) := h_pair
                  have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
                  rw [hs₀, Set.inter_self] at h_inter
                  exact absurd h_inter h_lc_nonempty.ne_empty
                · have h_pair := List.pairwise_iff_get.mp hpw ⟨ilc, hilc⟩ ⟨i', hi'⟩ hgt
                  rw [hgetlc', hget''] at h_pair
                  have h2 : Disjoint (leftChild nba c_i p (w i)) e₀.s := h_pair
                  have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
                  rw [hs₀, Set.inter_self] at h_inter
                  exact absurd h_inter h_lc_nonempty.ne_empty
              subst h_idx_eq
              have h := hget'.symm.trans hgetlc
              rw [h]
            have h_in_empty : e'.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
              consolidated_lt_original_in_ranksAtEmpty ps
                ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ h_lc_mem h_lc_nonempty
                hunique e'.r ⟨e', he'mem, he's, rfl⟩ h_lt_orig
            have h_r_in_slice : e'.r ∈ (prune ps).slice.map (·.r) :=
              List.mem_map.mpr ⟨e', he'mem, rfl⟩
            have h_green : e'.r ∈ (prune ps).green :=
              (green_iff_in_slice_and_ranksAtEmpty ps e'.r).mpr ⟨h_r_in_slice, h_in_empty⟩
            have hslice_r : (pr.slice[u_lc_raw]'hu_lc_mem).r = e'.r := congrArg PreEntry.r hw_eq'
            exact hslice_r ▸ hdom_ps.trans (domRank_le_of_green ps e'.r h_green)
          exact ns_rank_ge_k_of_pruned_ge_poolSize nba c_i (w i) k hdom_ps
            h_arity_ge hsurj u_lc_raw hu_lc_mem (Or.inl h_pr_ge)
        exact h_gek u_lc (2*(p:ℕ)) h_ge hu_lc_mem h_lc_σ hp2 h_lc_ps_nonempty
          (by omega) (by omega) hpr_ulc_le
          (by rw [h_c1_rank_ns u_lc]; simp only [List.get_eq_getElem];
              exact h_ns_u_ge)
  · -- Right-child case: ρ(i+1) ∈ rightChild(c_i, p, w_i)
    have h_rc_nonempty : (rightChild nba c_i p (w i)).Nonempty := ⟨ρ (i+1), h_right⟩
    obtain ⟨e_surv, h_surv_mem, h_surv_s, h_surv_le⟩ :=
      nonempty_entry_survives_prune_rank_le ps
        ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ h_rc_mem h_rc_nonempty
    obtain ⟨u_raw, hu_raw_mem, hu_raw_eq⟩ := List.mem_iff_getElem.mp h_surv_mem
    have hu_raw_s : (pr.slice[u_raw]'hu_raw_mem).s = rightChild nba c_i p (w i) := by
      rw [hu_raw_eq, h_surv_s]
    have hu_raw_r : (pr.slice[u_raw]'hu_raw_mem).r ≤ (c_i.rank p : ℕ) := by
      rw [hu_raw_eq]; exact h_surv_le
    have hu_ns : u_raw < ns.length := hns_len ▸ hu_raw_mem
    have hu_ns_s : (ns[u_raw]'hu_ns).s = rightChild nba c_i p (w i) := by
      rw [normalize_get_s pr.slice u_raw hu_raw_mem]; exact hu_raw_s
    have hu_ns_r_le : (ns[u_raw]'hu_ns).r ≤ (c_i.rank p : ℕ) := by
      have h1 := normalize_dense_rank_le pr.slice u_raw hu_raw_mem h_inj
      have h2 : (pr.slice[u_raw]'hu_raw_mem).r ≤ (c_i.rank p : ℕ) := hu_raw_r
      exact Nat.le_trans h1 h2
    have hu_c_i1 : u_raw < c_i1.comp.arity := by rw [hc_i1_arity]; exact hu_ns
    let u : Fin c_i1.comp.arity := ⟨u_raw, hu_c_i1⟩
    have h_c_i1_sets_u : c_i1.comp.sets u = rightChild nba c_i p (w i) := by
      have hsets : c_i1.comp.sets u = (ns.get u).s := rfl
      have hu_get : (ns.get u).s = (ns[u_raw]'hu_ns).s := rfl
      rw [hsets, hu_get, hu_ns_s]
    have h_rho_in_c_i1_u : ρ (i+1) ∈ c_i1.comp.sets u := by
      rw [h_c_i1_sets_u]; exact h_right
    have hidx_i1 : c_i1.comp.idxOf (ρ (i+1)) = some u := by
      have h : ∃ j : Fin c_i1.comp.arity, ρ (i+1) ∈ c_i1.comp.sets j := ⟨u, h_rho_in_c_i1_u⟩
      show (if h : ∃ j : Fin c_i1.comp.arity, ρ (i+1) ∈ c_i1.comp.sets j
            then some (Classical.choose h) else none) = some u
      rw [dif_pos h]
      apply congrArg
      exact c_i1.comp.idxOf_unique (Classical.choose_spec h) h_rho_in_c_i1_u
    have h_at_i1 : profileAt nba w haccept ms0 hinit htrans (i + 1) = rankProfile c_i1.comp u := by
      have h_rc_i1 : ρ (i+1) ∈ c_i1.comp.Q_t := by
        rw [Component.Q_t, Set.mem_iUnion]; exact ⟨u, h_rho_in_c_i1_u⟩
      show rankProfileOf c_i1.comp (ρ (i+1)) h_rc_i1 = rankProfile c_i1.comp u
      unfold rankProfileOf
      rw [hidx_i1]
    rw [h_at_i1]
    -- Thesis (det:1468-1496): the k-cut can only decrease through the pipeline.
    -- Step: right branch = same rank. Prune: domRank ≥ k → <k part unchanged.
    -- Normalize: closes gaps → lex smaller, same length.
    -- Under domRank ≥ k: <k ancestors' ranks are EXACTLY preserved (no <k red/green).
    -- The node's rank can only decrease (prune) or stay (exact survival if <k).
    -- So kcut(rp c_{i+1} u) ≤ kcut(rp c_i p): same <k prefix, boundary ≤.
    -- For c_i.rank p < k: entire profile <k, same length, pointwise ≤.
    -- For c_i.rank p ≥ k: <k prefix unchanged, boundary ≤.
    by_cases hp_rank : (c_i.rank p : ℕ) < k
    · -- ANC <k case: apply cross_component_profileLEk_chain with P j := c_i.rank j < k.
      have h_ψ_p : ψ p = u := by
        -- Both ψ p (via rc_survives_position's choose) and u (explicit survival)
        -- are positions in pr.slice with .s = rightChild c_i p (w i).
        -- Pairwise disjointness + nonemptiness of pr.slice sets force the
        -- position to be unique → ψ p = u.
        unfold ψ
        rw [dif_pos hp_rank]
        have h_surv := rc_survives_position nba c_i (w i) k p hdom_ps hp_rank
        have h_choose_pr : h_surv.choose < pr.slice.length := h_surv.choose_spec.choose
        have h_choose_s : (pr.slice.get ⟨h_surv.choose, h_choose_pr⟩).s =
            rightChild nba c_i p (w i) := h_surv.choose_spec.choose_spec.1
        have h_u_s : (pr.slice.get ⟨u_raw, hu_raw_mem⟩).s =
            rightChild nba c_i p (w i) := by
          rw [List.get_eq_getElem]; exact hu_raw_s
        have h_disjoint : ∀ (a b : Fin pr.slice.length),
            (pr.slice.get a).s = (pr.slice.get b).s → a = b := by
          intro a b h_eq
          have hpr_pw : (pr.slice).Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
            prune_slice_pairwise_disjoint ps (step_pairwise_disjoint nba c_i (w i))
          have h_ne_all : ∀ e ∈ pr.slice, e.s.Nonempty := prune_keeps_nonempty ps
          by_contra h_ne_ab
          have h_ne_val : (a : ℕ) ≠ (b : ℕ) := by
            intro hv; exact h_ne_ab (Fin.ext hv)
          have h_sigma : (a : ℕ) < (b : ℕ) ∨ (b : ℕ) < (a : ℕ) := by omega
          rcases h_sigma with hab | hba
          · have h_pair : Disjoint (pr.slice.get a).s (pr.slice.get b).s :=
              List.pairwise_iff_get.mp hpr_pw a b hab
            have h_ne_a : (pr.slice.get a).s.Nonempty :=
              h_ne_all _ (List.get_mem _ _)
            have h_inter : (pr.slice.get a).s ∩ (pr.slice.get b).s = ∅ :=
              Set.disjoint_iff_inter_eq_empty.mp h_pair
            rw [← h_eq, Set.inter_self] at h_inter
            exact absurd h_inter h_ne_a.ne_empty
          · have h_pair : Disjoint (pr.slice.get b).s (pr.slice.get a).s :=
              List.pairwise_iff_get.mp hpr_pw b a hba
            have h_ne_b : (pr.slice.get b).s.Nonempty :=
              h_ne_all _ (List.get_mem _ _)
            have h_inter : (pr.slice.get b).s ∩ (pr.slice.get a).s = ∅ :=
              Set.disjoint_iff_inter_eq_empty.mp h_pair
            rw [h_eq, Set.inter_self] at h_inter
            exact absurd h_inter h_ne_b.ne_empty
        have h_same_pos := h_disjoint ⟨h_surv.choose, h_choose_pr⟩ ⟨u_raw, hu_raw_mem⟩
          (by rw [h_choose_s, h_u_s])
        have h_choose_idx : h_surv.choose = u_raw := congrArg Fin.val h_same_pos
        exact Fin.ext h_choose_idx
      rw [← h_ψ_p]
      exact cross_component_profileLEk_chain c_i c_i1.comp ψ
        (fun j => (c_i.rank j : ℕ) < k) h_ψ_rank h_ψ_parent h_parent_stays
        k p hp_rank
    · -- ≥k seam: c_i.rank p ≥ k — the generalized ≥k survivor lemma at
      -- u := the RC(p) survivor (step-entry at 2p+1, set = rightChild).
      have h_ge : k ≤ (c_i.rank p : ℕ) := Nat.not_lt.mp hp_rank
      have h_rank_def : (c_i1.comp.rank u : ℕ) = (ns.get ⟨u_raw, hu_ns⟩).r :=
        h_c1_rank_ns u
      have hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s) :=
        step_pairwise_disjoint nba c_i (w i)
      have hp21 : 2*(p:ℕ)+1 < ps.length := by
        obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
          (step_getElem?_rightChild nba c_i (w i) p)
        exact hbound
      have hrc_s : (ps[2*(p:ℕ)+1]'hp21).s = rightChild nba c_i p (w i) := by
        obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp
          (step_getElem?_rightChild nba c_i (w i) p)
        have hEq : (ps[2*(p:ℕ)+1]'hp21 : PreEntry Q) =
            (ps[2*(p:ℕ)+1]'hbound : PreEntry Q) := rfl
        rw [hEq, hget]
      have hne_rcp : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by
        rw [hrc_s]; exact h_rc_nonempty
      have hu_sigma : u_raw = ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length :=
        prune_slice_slot_eq_filter_count ps hdisj_ps (2*(p:ℕ)+1) hp21 hne_rcp
          u_raw hu_raw_mem (hu_raw_s.trans hrc_s.symm)
      have h_rank_u_ge : k ≤ (c_i1.comp.rank u : ℕ) := by
        rw [h_rank_def]
        have h_arity_ge : k ≤ c_i.arity := by
          have hpe := macroStateSeq_poolSize_eq_arity nba ms0 w htrans i hi1
          have hlt : (c_i.rank p : ℕ) < c_i.arity := by
            rw [hpe]; exact (c_i.rank p).isLt
          omega
        have h_ns := prune_survivor_rank_ge nba c_i (w i) k hdom_ps
          h_arity_ge hsurj
          ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ h_rc_mem h_rc_nonempty h_ge
          u_raw hu_raw_mem hu_raw_s
        simp only [List.get_eq_getElem] at h_ns ⊢
        exact h_ns
      exact h_gek u (2*(p:ℕ)+1) h_ge hu_raw_mem hu_sigma hp21 hne_rcp
        (by omega) (by omega) hu_raw_r h_rank_u_ge

set_option maxHeartbeats 800000 in
/-- **hmono: per-transition profile monotonicity (det:1454–1496).**
    Thin wrapper: the position bridge (`run_transition_position`)
    feeds `step_profile_mono`; the position monotonicity `p ≤ pos_i` is
    `profile_monotone`; transitivity closes. -/
lemma hmono_step (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i : ℕ) (hi1 : 0 < i)
    (hdom_i : k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank) :
    profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (profileAt nba w haccept ms0 hinit htrans i) := by
  let ρ := acceptingRun nba w haccept
  let ms_i := macroStateSeq nba ms0 w htrans i
  let c_i := ms_i.comp
  let poolSize := ms_i.poolSize
  have h_rc_i := run_containment nba w haccept ms0 hinit htrans i
  have h_rc_i1 := run_containment nba w haccept ms0 hinit htrans (i + 1)
  have h_tr := acceptingRun_trans nba w haccept i
  -- Step 1: ρ(i) is at position pos_i in c_i
  have h_pos_i : ∃ pos_i : Fin c_i.arity,
      c_i.idxOf (ρ i) = some pos_i ∧ ρ i ∈ c_i.sets pos_i := by
    rw [Component.Q_t, Set.mem_iUnion] at h_rc_i
    obtain ⟨pos_i, hpos_i⟩ := h_rc_i
    refine ⟨pos_i, ?_, hpos_i⟩
    have h : ∃ j : Fin c_i.arity, ρ i ∈ c_i.sets j := ⟨pos_i, hpos_i⟩
    show (if h : ∃ j : Fin c_i.arity, ρ i ∈ c_i.sets j
          then some (Classical.choose h) else none) = some pos_i
    rw [dif_pos h]
    apply congrArg
    exact c_i.idxOf_unique (Classical.choose_spec h) hpos_i
  obtain ⟨pos_i, hidx_i, h_rho_in_pos_i⟩ := h_pos_i
  -- profileAt i = rankProfile c_i pos_i
  have h_at_i : profileAt nba w haccept ms0 hinit htrans i = rankProfile c_i pos_i := by
    unfold profileAt rankProfileOf
    rw [hidx_i]
  -- Step 2: ρ(i+1) ∈ setImage(c_i.sets pos_i, w i)
  have h_img_pos : ρ (i+1) ∈ nba.setImage (c_i.sets pos_i) (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rho_in_pos_i, h_tr⟩
  -- Step 3: ρ(i+1) ∈ reducedSucc(c_i, p, w i) for some p ≤ pos_i
  have h_img_qt : ρ (i+1) ∈ nba.setImage c_i.Q_t (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rc_i, h_tr⟩
  have h_eq_union : (⋃ j : Fin c_i.arity, reducedSucc nba c_i j (w i))
      = nba.setImage c_i.Q_t (w i) :=
    reducedSucc_union_eq_image nba c_i (w i)
  rw [← h_eq_union] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  -- Key: p ≤ pos_i (if p > pos_i, then S_{pos_i} ⊆ leftUnion p,
  -- so setImage(S_{pos_i}) ⊆ setImage(leftUnion p), contradicting reducedSucc)
  have hp_le : (p : ℕ) ≤ (pos_i : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_i : ℕ) < p := by omega
    -- S_{pos_i} ⊆ leftUnion c_i p (since pos_i < p)
    have h_subset : c_i.sets pos_i ⊆ leftUnion c_i p := by
      intro q hq
      simp only [leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_i, hp_gt⟩, hq⟩
    -- setImage(S_{pos_i}) ⊆ setImage(leftUnion p)
    have h_img_subset : nba.setImage (c_i.sets pos_i) (w i)
        ⊆ nba.setImage (leftUnion c_i p) (w i) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    -- ρ(i+1) ∈ setImage(leftUnion p) (from h_img_pos + subset)
    have h_in_left : ρ (i+1) ∈ nba.setImage (leftUnion c_i p) (w i) :=
      h_img_subset h_img_pos
    -- reducedSucc(c_i, p) = setImage(S_p) \ setImage(leftUnion p)
    -- So ρ(i+1) ∈ setImage(leftUnion p) → ρ(i+1) ∉ reducedSucc(c_i, p)
    rw [reducedSucc] at hp_reduced
    exact absurd h_in_left hp_reduced.2
  -- Step 4: Step monotonicity (the pipeline correspondence)
  have h_step_mono : profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (rankProfile c_i p) :=
    step_profile_mono nba w haccept ms0 hinit htrans k i hi1 hdom_i p
      hp_reduced
  -- Step 5: Position monotonicity (p ≤ pos_i → profileLEk)
  have h_pos_mono : profileLEk k (rankProfile c_i p) (rankProfile c_i pos_i) := by
    have h_at_i' : profileAt nba w haccept ms0 hinit htrans i = rankProfile c_i pos_i := h_at_i
    rw [← h_at_i']
    -- Need: profileLEk k (rankProfile c_i p) (profileAt i)
    -- profileAt i = rankProfileOf c_i (ρ i) h_rc_i = rankProfile c_i pos_i
    obtain ⟨q_p, hq_p_mem⟩ := Component.nonempty c_i p
    have hq_p_qt : q_p ∈ c_i.Q_t := by
      rw [Component.Q_t, Set.mem_iUnion]; exact ⟨p, hq_p_mem⟩
    have hidx_q_p : c_i.idxOf q_p = some p := by
      have h : ∃ j : Fin c_i.arity, q_p ∈ c_i.sets j := ⟨p, hq_p_mem⟩
      show (if h : ∃ j : Fin c_i.arity, q_p ∈ c_i.sets j
            then some (Classical.choose h) else none) = some p
      rw [dif_pos h]
      apply congrArg
      exact c_i.idxOf_unique (Classical.choose_spec h) hq_p_mem
    have h_at_q_p : rankProfileOf c_i q_p hq_p_qt = rankProfile c_i p := by
      unfold rankProfileOf; rw [hidx_q_p]
    have h_at_rho : rankProfileOf c_i (ρ i) h_rc_i = rankProfile c_i pos_i := by
      unfold rankProfileOf; rw [hidx_i]
    rw [show profileAt nba w haccept ms0 hinit htrans i = rankProfileOf c_i (ρ i) h_rc_i from rfl]
    rw [h_at_rho]
    have h_mono := profile_monotone c_i k h_rc_i hq_p_qt
      pos_i h_rho_in_pos_i p hq_p_mem hp_le
    rw [h_at_rho, h_at_q_p] at h_mono
    exact h_mono
  -- Step 6: Transitivity
  rw [← h_at_i] at h_pos_mono
  exact profileLEk_trans k h_step_mono h_pos_mono

/-- **hmono: cross-step profile monotonicity (det:1454–1496).**
    For all i ≥ 1, `profileLEk k (profileAt (i+1)) (profileAt i)`.
    Room-free: the pipeline's k-cut preservation (`step_profile_mono`) needs
    only the per-step `domRank ≥ k` fact. -/
lemma hmono_lemma
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ)
    (hdomrank_ge_k : ∀ i ≥ 1,
      k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank) :
    ∀ i ≥ 1, profileLEk k
      (profileAt nba w haccept ms0 hinit htrans (i + 1))
      (profileAt nba w haccept ms0 hinit htrans i) := by
  intro i hi
  exact hmono_step nba w haccept ms0 hinit htrans k i hi (hdomrank_ge_k i hi)

/-- **`red = ∅` forces the arity to double:** if no rank disappears in a
    step, every pre-slice rank survives (`slice_length_eq_of_red_empty`), so
    the pruned slice keeps all `2 · arity` entries. -/
lemma arity_doubles_of_red_empty (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ)
    (hred : (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).red = ∅) :
    (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity =
      2 * (macroStateSeq nba ms0 w htrans i).comp.arity := by
  have h := slice_length_eq_of_red_empty
    (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))
    (step_ranks_nodup_gen nba (macroStateSeq nba ms0 w htrans i).comp (w i)) hred
  rw [step_length nba (macroStateSeq nba ms0 w htrans i).comp (w i)] at h
  rw [macroStateSeq_succ nba ms0 w htrans i]
  show (normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice).length
      = 2 * (macroStateSeq nba ms0 w htrans i).comp.arity
  rw [normalize_length]
  exact h

/-- **Some rank disappears infinitely often** (`red ≠ ∅` i.o.): otherwise the
    arity doubles each step (`arity_doubles_of_red_empty`), contradicting the
    global bound `arity ≤ |Q|` (`Component.arity_le_card`). This excludes the
    "`A = ∅` forever" regime: at a late enough step the dominating-rank
    transition always has an active rank. -/
lemma red_ne_empty_io (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∀ d, ∃ i ≥ d,
      (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).red ≠ ∅ := by
  intro d
  by_contra hcon
  push_neg at hcon
  have hdoub : ∀ i ≥ d, (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity =
      2 * (macroStateSeq nba ms0 w htrans i).comp.arity := by
    intro i hi
    exact arity_doubles_of_red_empty nba w haccept ms0 hinit htrans i (hcon i hi)
  have hgrow : ∀ t, 2 ^ t ≤ (macroStateSeq nba ms0 w htrans (d + t)).comp.arity := by
    intro t
    induction t with
    | zero =>
      show 1 ≤ (macroStateSeq nba ms0 w htrans (d + 0)).comp.arity
      exact (macroStateSeq nba ms0 w htrans (d + 0)).comp.arity_pos
    | succ t ih =>
      have h1 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
      rw [h1]
      calc 2 ^ t * 2 ≤ (macroStateSeq nba ms0 w htrans (d + t)).comp.arity * 2 :=
            Nat.mul_le_mul ih (Nat.le_refl 2)
        _ = 2 * (macroStateSeq nba ms0 w htrans (d + t)).comp.arity := by
            rw [mul_comm]
        _ = (macroStateSeq nba ms0 w htrans ((d + t) + 1)).comp.arity :=
            (hdoub (d + t) (by omega)).symm
        _ = (macroStateSeq nba ms0 w htrans (d + (t + 1))).comp.arity := by
            rw [show d + (t + 1) = (d + t) + 1 from by omega]
  -- Contradiction: arity cannot exceed |Q|, but 2^t eventually does.
  have hpow : Fintype.card Q < 2 ^ (Fintype.card Q) := by
    induction (Fintype.card Q) with
    | zero => decide
    | succ n ih =>
      have h2n : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      rw [h2n]
      omega

  have hbound := hgrow (Fintype.card Q)
  have hcard : (macroStateSeq nba ms0 w htrans (d + Fintype.card Q)).comp.arity
      ≤ Fintype.card Q := Component.arity_le_card _
  omega

/-- **Smallest infinitely-occurring value of a bounded sequence** (thesis
    det:1441: `k` is the smallest dominating rank appearing infinitely
    often). From `f i < B ∀i`: pigeonhole gives one value occurring i.o.;
    taking the smallest kills every smaller value eventually. -/
lemma exists_smallest_io_of_bounded (f : ℕ → ℕ) (B : ℕ) (hB : ∀ i, f i < B) :
    ∃ k, (∃ N, ∀ i ≥ N, k ≤ f i) ∧ (∀ d, ∃ i ≥ d, f i = k) := by
  classical
  have h_inf : ∃ v, {i | f i = v}.Infinite := by
    obtain ⟨⟨v, hv⟩, hinf⟩ := Finite.exists_infinite_fiber
      (fun i : ℕ => (⟨f i, hB i⟩ : Fin B))
    refine ⟨v, ?_⟩
    have heq : {i | f i = v} =
        (fun i : ℕ => (⟨f i, hB i⟩ : Fin B)) ⁻¹' {⟨v, hv⟩} := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Fin.mk.injEq]
    rw [heq]
    exact Set.infinite_coe_iff.mp hinf
  obtain ⟨v, hv⟩ := h_inf
  set S : Set ℕ := { v | {i | f i = v}.Infinite } with hS
  have hne : S.Nonempty := ⟨v, hv⟩
  set k := sInf S with hk
  have hk_mem : {i | f i = k}.Infinite := Nat.sInf_mem hne
  refine ⟨k, ?_, ?_⟩
  · have hfin_below : ∀ j < k, {i | f i = j}.Finite := by
      intro j hj
      by_contra hn
      have hinf_j : {i | f i = j}.Infinite := Set.not_finite.mp hn
      have hjS : j ∈ S := hinf_j
      have hjk : j < sInf S := hk ▸ hj
      exact Nat.notMem_of_lt_sInf hjk hjS
    have hunion : (⋃ j ∈ Finset.range k, {i | f i = j}).Finite :=
      Set.Finite.biUnion (Set.toFinite _)
        (fun j hj => hfin_below j (Finset.mem_range.mp (Finset.mem_coe.mp hj)))
    obtain ⟨N, hN⟩ := hunion.bddAbove
    refine ⟨N + 1, fun i hi => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmemU : i ∈ (⋃ j ∈ Finset.range k, {i | f i = j}) := by
      rw [Set.mem_iUnion]
      refine ⟨f i, ?_⟩
      rw [Set.mem_iUnion]
      exact ⟨Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩
    have : i ≤ N := hN hmemU
    omega
  · intro d
    obtain ⟨i, hi_mem, hi_gt⟩ := hk_mem.exists_gt d
    exact ⟨i, Nat.le_of_lt hi_gt, hi_mem⟩

/-- **WP-D extraction (thesis det:1441):** the dominating-rank sequence takes
    finitely many values (each is `< poolSize + arity ≤ 2|Q|` from step 1 on,
    and `< ms0.poolSize + 2|Q| + 2` at step 0), so there is a smallest
    infinitely-occurring dominating rank `k`: eventually `k ≤ domRank_i`,
    and `domRank_i = k` infinitely often. -/
lemma exists_domRank_k (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∃ k, (∃ N, ∀ i ≥ N,
        k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank) ∧
      (∀ d, ∃ i ≥ d,
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank = k) := by
  classical
  have hB : ∀ i, (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank
      < ms0.poolSize + 2 * Fintype.card Q + 2 := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases domRank_le_poolSize_plus_arity nba
          (macroStateSeq nba ms0 w htrans 0).comp (w 0) with h | h
      · have hP0 : (macroStateSeq nba ms0 w htrans 0).poolSize = ms0.poolSize := rfl
        have har := Component.arity_le_card
          (macroStateSeq nba ms0 w htrans 0).comp
        omega
      · omega
    · rcases domRank_le_poolSize_plus_arity nba
          (macroStateSeq nba ms0 w htrans i).comp (w i) with h | h
      · have hpc := macroStateSeq_poolSize_le_card nba ms0 w htrans i hi
        have har := Component.arity_le_card (macroStateSeq nba ms0 w htrans i).comp
        omega
      · omega
  exact exists_smallest_io_of_bounded _ _ hB

/-- **WP-D activity form (thesis det:1482–1490):** below the extracted `k`,
    no rank is active eventually: an active rank `v < k` would force
    `domRank ≤ v < k`, contradicting the eventual domination `k ≤ domRank`.
    Vacuous on `A = ∅` steps (where the dominating rank is the `2|Q|+1`
    default). -/
lemma active_below_k_finite (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (N : ℕ)
    (hN : ∀ i ≥ N,
      k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank) :
    ∀ i ≥ N, ∀ v < k,
      v ∉ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).green ∧
      v ∉ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).red := by
  intro i hi v hv
  constructor
  · intro hmem
    have hle := domRank_le_of_green
      (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) v hmem
    have hdom := hN i hi
    omega
  · intro hmem
    have hle := domRank_le_of_red
      (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) v hmem
    have hdom := hN i hi
    omega

/-- **WP-D frozen-count reduction:** if `k ≤ domRank` and `k ≤ arity` at a
    transition (i ≥ 1), then at least `k` entries of the pruned slice have
    rank `< k`.  For every `v < k`: `v` occurs as a component rank
    (`macroStateSeq_rank_surj_succ`), and its right-child entry survives the
    prune at EXACTLY rank `v` (`rc_survives_position_exact`); the surviving
    ranks are pairwise distinct, so the `k` values `0..k-1` are `k` distinct
    filter entries. -/
lemma frozen_of_arity_ge (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i : ℕ) (hi : 1 ≤ i)
    (hdom : k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
      (w i))).domRank)
    (har : k ≤ (macroStateSeq nba ms0 w htrans i).comp.arity) :
    k ≤ List.length (List.filter (fun e => e.r < k)
      (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice) := by
  classical
  set msi := macroStateSeq nba ms0 w htrans i with hmsi
  set sl := (prune (step nba msi.comp (w i))).slice with hsl
  -- every v < k occurs as the rank of a filter entry
  have hsub : ∀ v < k, v ∈ (sl.filter (fun e => e.r < k)).map (·.r) := by
    intro v hv
    have hv_arity : v < msi.comp.arity := Nat.lt_of_lt_of_le hv har
    obtain ⟨j, hj⟩ := macroStateSeq_rank_surj_succ nba ms0 w htrans i hi v hv_arity
    obtain ⟨idx, hidx, _, hr⟩ :=
      rc_survives_position_exact nba msi.comp (w i) k j hdom (by rw [hj]; exact hv)
    have hmem : (sl.get ⟨idx, hidx⟩ : PreEntry Q) ∈ sl := List.getElem_mem hidx
    have hmem' : (sl.get ⟨idx, hidx⟩ : PreEntry Q) ∈ sl.filter (fun e => e.r < k) := by
      refine List.mem_filter.mpr ⟨hmem, ?_⟩
      rw [hr, hj]
      exact decide_eq_true_iff.mpr hv
    exact List.mem_map.mpr ⟨sl.get ⟨idx, hidx⟩, hmem', by rw [hr, hj]⟩
  -- the surviving ranks are pairwise distinct
  have hnodup : ((sl.filter (fun e => e.r < k)).map (·.r)).Nodup := by
    have h1 : (sl.map (·.r)).Nodup := by
      refine prune_ranks_nodup (step nba msi.comp (w i)) ?_
      exact step_ranks_nodup_gen nba msi.comp (w i)
    refine h1.sublist ?_
    exact List.Sublist.map (fun x : PreEntry Q => x.r) List.filter_sublist
  -- the counting: k distinct values ⟹ the filter has ≥ k entries
  have hcard : (Finset.range k).card
      ≤ ((sl.filter (fun e => e.r < k)).map (·.r)).toFinset.card := by
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_range] at hv
    exact List.mem_toFinset.mpr (hsub v hv)
  have hnoduplen : ((sl.filter (fun e => e.r < k)).map (·.r)).toFinset.card
      = ((sl.filter (fun e => e.r < k)).map (·.r)).length :=
    List.toFinset_card_of_nodup hnodup
  have hmaplen : ((sl.filter (fun e => e.r < k)).map (·.r)).length
      = (sl.filter (fun e => e.r < k)).length := List.length_map _
  have hrcard : (Finset.range k).card = k := Finset.card_range k
  omega

/-- **Soundness (det:1454–1536): if the NBA accepts `w`, the DPA accepts `w`.**

    This theorem assembles the four proof steps:
    1. Profile monotonicity (`hmono`): profiles get lex-smaller at each step.
    2. Profile stabilization (`profileAt_stabilizes`): k-cuts stabilize after `i₀`.
    3. Last rank ≥ k (`step3_4_combined`): after stabilization, the last rank
       in the k-cut is ≥ k (the rank is "active").
    4. Conclusion (`soundness_conclusion`): rank `k` is active i.o. and never
       red → priority `2k` is the smallest i.o. priority → DPA accepts.

    `hmono` is discharged from `hmono_lemma` (room-free: needs only
    `hdomrank_ge_k`); `hpool_ge_k`/`hfrozen` feed the step3 engine
    (`step3_4_combined`) where they are justified by step 3's `mᵢ ≥ k`.
    `hbounded` is discharged automatically by `profileAt_hbounded`.
    Step 4 needs `k` to be the *smallest infinitely-occurring dominating
    rank* (det:1441 — exactly what `exists_domRank_k` provides: the i.o.-hits
    hypothesis here, plus `hdomrank_ge_k` for the eventual domination) and
    positive (`hk_pos`, matching the thesis's 1-based ranks); the
    `domRank ≥ k` hypothesis bounds below ranks before stabilization.
    The "k is active i.o." half runs on the i.o.-hits: at a hit, `A = ∅`
    would force the default `2|Q|+1` dominating rank (≠ k, since a hit at
    `i ≥ 1` bounds `k ≤ 2|Q|`), so `k = min A ∈ A`; `k ∈ red` is killed by
    the k-never-red engine; hence `k ∈ green` and priority `2k`.
    The theorem is fully proven (0 errors, 0 `sorry`s). -/
theorem soundness (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ)
    (hdomrank_ge_k : ∃ N, ∀ i ≥ N,
      k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank)
    (hpool_ge_k : ∃ N, ∀ i ≥ N,
      k ≤ (macroStateSeq nba ms0 w htrans i).poolSize)
    (hfrozen : ∃ N, ∀ i ≥ N, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice))
    -- The stabilized dominating rank is ≥ 1 (thesis: ranks are 1-based; our
    -- 0-based model mirrors this via the `minD 1` / `max 1` defaults).
    (hk_pos : 1 ≤ k)
    -- k is the smallest infinitely-occurring dominating rank (thesis
    -- det:1441): it occurs as the dominating rank infinitely often.
    (hk_hits : ∀ d, ∃ i ≥ d,
      (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank = k) :
    -- The smallest infinitely-often priority is even.
    ∃ m, (∀ j, ∃ i ≥ j,
      (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).priority = m) ∧
      Even m ∧
      ∀ m' < m, ∃ i₀, ∀ i ≥ i₀,
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).priority ≠ m' := by
  -- The three hypotheses are eventual (thesis det:1441's k only dominates the
  -- dominating-rank sequence from some point on). Unpack the thresholds and
  -- run the machinery on the tail: per-step monotonicity from M on, then
  -- profile stabilization along `fun i => profileAt (M + i)`.
  obtain ⟨N₁, hdom_ev⟩ := hdomrank_ge_k
  obtain ⟨N₂, hpool_ev⟩ := hpool_ge_k
  obtain ⟨N₃, hfrozen_ev⟩ := hfrozen
  -- A tail threshold dominating all three thresholds.  Introduced as a plain
  -- fvar with linear facts (`max` appears only in the witness term; `omega`
  -- cannot see through `max` atoms).
  obtain ⟨M, hM_dom, hM_pool, hM_frz, hM_pos⟩ :
      ∃ M, N₁ ≤ M ∧ N₂ ≤ M ∧ N₃ ≤ M ∧ 1 ≤ M :=
    ⟨max (max N₁ N₂) (max N₃ 1),
      Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ _),
      Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ _),
      Nat.le_trans (Nat.le_max_left N₃ 1) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right N₃ 1) (Nat.le_max_right _ _)⟩
  -- Per-step monotonicity (hmono_step) at every step i ≥ M: the eventual
  -- hypotheses fire since M bounds all three thresholds.
  have hmono_ev : ∀ i ≥ M,
      profileLEk k
        (profileAt nba w haccept ms0 hinit htrans (i + 1))
        (profileAt nba w haccept ms0 hinit htrans i) := by
    intro i hi
    exact hmono_step nba w haccept ms0 hinit htrans k i (by omega)
      (hdom_ev i (by omega))
  -- Discharge hbounded automatically via profileAt_hbounded.
  obtain ⟨bound, hbounded⟩ := profileAt_hbounded nba w haccept ms0 hinit htrans k
  -- Step 2: Profile stabilization → ∃ i₀, profiles k-cut stable for i ≥ i₀.
  -- Apply `profile_stabilizes` to the tail sequence `fun i => profileAt (M + i)`:
  -- monotonicity for the tail is `hmono_ev (M + i)`, which holds since
  -- `M + i ≥ M`.
  obtain ⟨i₀_shift, hstable_shift⟩ :=
    profile_stabilizes (fun i => profileAt nba w haccept ms0 hinit htrans (M + i))
      k bound (fun i => hmono_ev (M + i) (by omega))
      (fun i => hbounded (M + i))
  -- Shift back: stability from `M + i₀_shift` onward.  The extra `N₃ + 1`
  -- bound below ensures `hfrozen` fires at `i - 1` too (used by the
  -- arity-≥k derivation inside the k-never-red engine).
  obtain ⟨i₀, hi₀_stab, hi₀_frz'⟩ : ∃ i₀, M + i₀_shift ≤ i₀ ∧ N₃ + 1 ≤ i₀ :=
    ⟨max (M + i₀_shift) (N₃ + 1), Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have hi₀_pos : 1 ≤ i₀ := by omega
  have hi₀_dom : N₁ ≤ i₀ := by omega
  have hi₀_pool : N₂ ≤ i₀ := by omega
  have hi₀_frz : N₃ ≤ i₀ := by omega
  have hi₀_M : M ≤ i₀ := by omega
  have hstable : ∀ i ≥ i₀,
      profileEqk k (profileAt nba w haccept ms0 hinit htrans i)
                 (profileAt nba w haccept ms0 hinit htrans (i + 1)) := by
    intro i hi
    have hi_ge : M + i₀_shift ≤ i := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi_ge
    have h := hstable_shift (i₀_shift + j) (by omega)
    rw [show M + i₀_shift + j = M + (i₀_shift + j) from by omega]
    exact h
  -- Step 3+4: After stabilization, kcutLast k (profileAt i) ≥ k for i ≥ i₀.
  have h_step3_4 := step3_4_combined nba w haccept ms0 hinit htrans k i₀
    hstable (fun i hi => hmono_ev i (by omega)) hi₀_pos
    (fun i hi => hdom_ev i (by omega))
    (fun i hi => hpool_ev i (by omega))
    (fun i hi => hfrozen_ev i (by omega))
  -- Step 4 (green i.o.): rank k is active i.o. → priority 2k i.o.
  -- From h_step3_4: kcutLast ≥ k → k is active.
  -- From C1 + accepting run: k is visited i.o. → priority 2k appears i.o.
  -- Bridge: hgreen_io (no priority < 2k after i₀) + hgreen (priority 2k i.o.)
  -- → soundness_conclusion.

  -- The priority sequence.
  let priority := fun i => (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).priority

  -- hgreen_pre: after i₀, (1) domRank = k with some active rank → priority = 2k,
  -- and (2) if priority ≠ 2k then priority > 2k.
  have hk0 : ¬ k = 0 := by omega
  -- The k-never-red core (det:1518–1532), GENERALIZED over i so that the
  -- i.o.-hit witnesses below can invoke it at arbitrary late steps.
  have h_kill_red_gen : ∀ i ≥ i₀,
      (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank = k →
      k ∈ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).red →
      False := by
    intro i hi
    let ps_i := step nba (macroStateSeq nba ms0 w htrans i).comp (w i)
    have hdom : k ≤ (prune ps_i).domRank := hdom_ev i (by omega)
    intro hdom_eq hk_red
    -- (a) k = poolSize dies: every profile rank < poolSize = k, so
    --     kcutLast < k, contradicting h_step3_4.
    by_cases hkpool : k = (macroStateSeq nba ms0 w htrans i).poolSize
    · exfalso
      have h_rc_i := run_containment nba w haccept ms0 hinit htrans i
      have h_pos_i : ∃ pos_i : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
          (macroStateSeq nba ms0 w htrans i).comp.idxOf (acceptingRun nba w haccept i)
            = some pos_i ∧
          acceptingRun nba w haccept i
            ∈ (macroStateSeq nba ms0 w htrans i).comp.sets pos_i := by
          rw [Component.Q_t, Set.mem_iUnion] at h_rc_i
          obtain ⟨pos_i, hpos_i⟩ := h_rc_i
          refine ⟨pos_i, ?_, hpos_i⟩
          have h : ∃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
              acceptingRun nba w haccept i
                ∈ (macroStateSeq nba ms0 w htrans i).comp.sets j :=
            ⟨pos_i, hpos_i⟩
          show (if h : ∃ j : Fin (macroStateSeq nba ms0 w htrans i).comp.arity,
                acceptingRun nba w haccept i
                  ∈ (macroStateSeq nba ms0 w htrans i).comp.sets j
                then some (Classical.choose h) else none) = some pos_i
          rw [dif_pos h]
          apply congrArg
          exact (macroStateSeq nba ms0 w htrans i).comp.idxOf_unique
            (Classical.choose_spec h) hpos_i
      obtain ⟨pos_i, hidx_i, _⟩ := h_pos_i
      have h_at : profileAt nba w haccept ms0 hinit htrans i
          = rankProfile (macroStateSeq nba ms0 w htrans i).comp pos_i := by
        unfold profileAt rankProfileOf
        rw [hidx_i]
      have hlt : kcutLast k (profileAt nba w haccept ms0 hinit htrans i) < k := by
        rw [h_at]
        exact rankProfile_kcutLast_lt_of_rank_lt pos_i
          (by rw [hkpool]; exact Fin.isLt _)
      have h34 := h_step3_4 i hi
      omega
    · -- (b) k < poolSize: the rank-k entry e_k = RC(j₀) exists and is
      --     empty; the run state's entry e* survives with pruned rank
      --     > k (death lemma + k ∈ red), and the live case α̃(e*) > k
      --     ⟹ mᵢ₊₁ ≤ new-rank(σ) < α̃(e*) remains to be closed against
      --     mᵢ = mᵢ₊₁ (hstable) — see PLAN.md WP-2 item 6.
      have hpool_le : k ≤ (macroStateSeq nba ms0 w htrans i).poolSize :=
        hpool_ev i (by omega)
      have hklt : k < (macroStateSeq nba ms0 w htrans i).poolSize := by omega
      -- k ∈ img(α̂) (the first red_iff component) exhibits the entry.
      obtain ⟨h_hat, h_hat_not⟩ := (red_iff ps_i k).mp hk_red
      obtain ⟨e_k, he_k, hr_k⟩ := imgAlphaHat_rank_of_entry ps_i k h_hat
      -- e_k is the right child of the position j₀ with rank k.
      obtain ⟨j₀, hj₀s, hj₀r⟩ := step_rank_lt_poolSize_is_rightChild nba
        (macroStateSeq nba ms0 w htrans i).comp (w i) e_k he_k
        (by rw [hr_k]; exact hklt)
      -- e_k is EMPTY (rank_k_step_entry_empty).
      have h_empty := rank_k_step_entry_empty nba
        (macroStateSeq nba ms0 w htrans i).comp (w i) k hdom_eq hk_red
        e_k he_k hr_k
      -- The run state's successor entry e* at the reducedSucc
      -- position p ≤ pos_i.
      obtain ⟨pos_i, p, hidx_i, h_rho_in_pos_i, hp_le, hp_lr⟩ :=
        run_succ_in_step_entry nba w haccept ms0 hinit htrans i
      -- e* is the LC(p) or RC(p) step entry; it contains ρ(i+1),
      -- hence is nonempty.  The witness also records e*'s slot index
      -- (2p for the left child, 2p+1 for the right child).
      have hlen_step : (step nba
          (macroStateSeq nba ms0 w htrans i).comp (w i)).length
          = 2 * (macroStateSeq nba ms0 w htrans i).comp.arity :=
        step_length nba (macroStateSeq nba ms0 w htrans i).comp (w i)
      have h2p : 2 * (p : ℕ) < (step nba
          (macroStateSeq nba ms0 w htrans i).comp (w i)).length := by
        rw [hlen_step]; have := p.isLt; omega
      have h2p1 : 2 * (p : ℕ) + 1 < (step nba
          (macroStateSeq nba ms0 w htrans i).comp (w i)).length := by
        rw [hlen_step]; have := p.isLt; omega
      have h_lc_or_rc : (acceptingRun nba w haccept (i + 1)
            ∈ leftChild nba (macroStateSeq nba ms0 w htrans i).comp p (w i)
          ∨ acceptingRun nba w haccept (i + 1)
            ∈ rightChild nba (macroStateSeq nba ms0 w htrans i).comp p (w i))
          ∧ ∃ e_star : PreEntry Q, e_star ∈ step nba
              (macroStateSeq nba ms0 w htrans i).comp (w i) ∧
            e_star.s.Nonempty ∧
            acceptingRun nba w haccept (i + 1) ∈ e_star.s ∧
            ((step nba (macroStateSeq nba ms0 w htrans i).comp (w i))[2 * (p : ℕ)]'h2p
                = e_star
              ∨ (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))[2 * (p : ℕ) + 1]'h2p1
                = e_star) := by
        rcases hp_lr with hL | hR
        · refine ⟨Or.inl hL, ?_⟩
          exact ⟨⟨leftChild nba (macroStateSeq nba ms0 w htrans i).comp p (w i),
            (macroStateSeq nba ms0 w htrans i).poolSize + (p : ℕ)⟩,
            List.mem_iff_getElem?.mpr ⟨2 * (p : ℕ),
              step_getElem?_leftChild nba
                (macroStateSeq nba ms0 w htrans i).comp (w i) p⟩,
            ⟨acceptingRun nba w haccept (i + 1), hL⟩, hL,
            Or.inl (List.getElem?_eq_some_iff.mp (step_getElem?_leftChild nba
              (macroStateSeq nba ms0 w htrans i).comp (w i) p)).2⟩
        · refine ⟨Or.inr hR, ?_⟩
          exact ⟨⟨rightChild nba (macroStateSeq nba ms0 w htrans i).comp p (w i),
            ((macroStateSeq nba ms0 w htrans i).comp.rank p : ℕ)⟩,
            List.mem_iff_getElem?.mpr ⟨2 * (p : ℕ) + 1,
              step_getElem?_rightChild nba
                (macroStateSeq nba ms0 w htrans i).comp (w i) p⟩,
            ⟨acceptingRun nba w haccept (i + 1), hR⟩, hR,
            Or.inr (List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba
              (macroStateSeq nba ms0 w htrans i).comp (w i) p)).2⟩
      obtain ⟨h_or, ⟨e_star, he_star, hne_star, h_rho_star, h_slot⟩⟩ := h_lc_or_rc
      -- A survivor of e*'s set cannot have pruned rank k (k ∈ red).
      have h_ne_k : ∀ e' ∈ (prune (step nba
          (macroStateSeq nba ms0 w htrans i).comp (w i))).slice,
          e'.s = e_star.s → e'.r ≠ k := by
        intro e' he' hs' hr_eq
        exact h_hat_not (List.mem_map.mpr ⟨e', he', hr_eq⟩)
      -- A survivor of e*'s set has pruned rank > k.
      have h_gt : ∀ e' ∈ (prune (step nba
          (macroStateSeq nba ms0 w htrans i).comp (w i))).slice,
          e'.s = e_star.s → k < e'.r := by
        intro e' he' hs'
        have hne : e'.r ≠ k := h_ne_k e' he' hs'
        rcases Nat.lt_or_ge e'.r k with hlt | hge
        · -- α̃ < k: the death lemma + h_step3_4 at i+1
          exfalso
          have h0 := List.mem_iff_getElem?.mp he'
          obtain ⟨n, hn_get⟩ := h0
          obtain ⟨hn, hn_get⟩ := List.getElem?_eq_some_iff.mp hn_get
          have hn_arr : n < (normalize (prune (step nba
              (macroStateSeq nba ms0 w htrans i).comp (w i))).slice).length := by
            rw [normalize_length]; exact hn
          -- pos_{i+1} and its idxOf form
          have h_rc_i1 := run_containment nba w haccept ms0 hinit htrans (i + 1)
          rw [Component.Q_t, Set.mem_iUnion] at h_rc_i1
          obtain ⟨pos_i1, h_rho_i1⟩ := h_rc_i1
          have h_idx_i1 : (macroStateSeq nba ms0 w htrans (i + 1)).comp.idxOf
              (acceptingRun nba w haccept (i + 1)) = some pos_i1 := by
            show (if h : ∃ j : Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity,
                acceptingRun nba w haccept (i + 1)
                  ∈ (macroStateSeq nba ms0 w htrans (i + 1)).comp.sets j
                then some (Classical.choose h) else none) = some pos_i1
            have hwit : ∃ j : Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity,
                acceptingRun nba w haccept (i + 1)
                  ∈ (macroStateSeq nba ms0 w htrans (i + 1)).comp.sets j :=
              ⟨pos_i1, h_rho_i1⟩
            rw [dif_pos hwit]
            apply congrArg
            exact (macroStateSeq nba ms0 w htrans (i + 1)).comp.idxOf_unique
              (Classical.choose_spec hwit) h_rho_i1
          -- ρ(i+1) lies in the ⟨n⟩-slot's set
          have h_rho_in_n : acceptingRun nba w haccept (i + 1)
              ∈ (macroStateSeq nba ms0 w htrans (i + 1)).comp.sets
              (⟨n, hn_arr⟩ : Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity) := by
            have h2 : (macroStateSeq nba ms0 w htrans (i + 1)).comp.sets
                (⟨n, hn_arr⟩ : Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity)
                = ((normalize (prune (step nba
                    (macroStateSeq nba ms0 w htrans i).comp (w i))).slice)[n]'hn_arr).s := by
              simp only [macroStateSeq, macroTransition, msComponentTransition,
                preSliceToComponent_normalize, preSliceToComponent, List.get_eq_getElem,
                Fin.val_mk]
              rfl
            rw [h2,
              normalize_get_s (prune (step nba
                (macroStateSeq nba ms0 w htrans i).comp (w i))).slice n hn,
              hn_get, hs']
            exact h_rho_star
          have h_pos_eq : pos_i1 =
              (⟨n, hn_arr⟩ : Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity) :=
            (macroStateSeq nba ms0 w htrans (i + 1)).comp.idxOf_unique
              h_rho_i1 h_rho_in_n
          -- the death lemma
          have hdeath := kcutLast_lt_of_survivor_rank_lt nba
            (macroStateSeq nba ms0 w htrans i) (w i)
            (htrans i (macroStateSeq nba ms0 w htrans i)) k
            (⟨n, hn_arr⟩ :
              Fin (normalize (prune (step nba
                (macroStateSeq nba ms0 w htrans i).comp (w i))).slice).length)
            (by
              have hrlt : ((prune (step nba
                  (macroStateSeq nba ms0 w htrans i).comp (w i))).slice[n]'hn).r < k := by
                rw [hn_get]
                exact hlt
              exact hrlt)
          -- connect profileAt (i+1) to the transition component's rank at ⟨n⟩
          have h_at_i1 : profileAt nba w haccept ms0 hinit htrans (i + 1)
              = rankProfile (hpsiComponent nba
                  (macroStateSeq nba ms0 w htrans i).comp (w i)
                  (htrans i (macroStateSeq nba ms0 w htrans i)))
                (⟨n, hn_arr⟩ : Fin (hpsiComponent nba
                  (macroStateSeq nba ms0 w htrans i).comp (w i)
                  (htrans i (macroStateSeq nba ms0 w htrans i))).arity) := by
            unfold profileAt rankProfileOf
            rw [h_idx_i1, h_pos_eq]
            rfl
          have hdeath' : kcutLast k (rankProfile (hpsiComponent nba
              (macroStateSeq nba ms0 w htrans i).comp (w i)
              (htrans i (macroStateSeq nba ms0 w htrans i)))
            (⟨n, hn_arr⟩ : Fin (hpsiComponent nba
              (macroStateSeq nba ms0 w htrans i).comp (w i)
              (htrans i (macroStateSeq nba ms0 w htrans i))).arity)) < k :=
            hdeath
          have h34 := h_step3_4 (i + 1) (by omega)
          rw [h_at_i1] at h34
          omega
        · omega
      -- The RC-case rank constraint: if e* = RC(p) then rank p > k
      -- (else psi_survivor_rank_exact exhibits a survivor of e*'s set
      -- with pruned rank = rank p < k, contradicting h_gt).
      have h_rc_rank : e_star.s = rightChild nba
          (macroStateSeq nba ms0 w htrans i).comp p (w i) →
          k < ((macroStateSeq nba ms0 w htrans i).comp.rank p : ℕ) := by
        intro hq
        by_contra hge
        rcases Nat.lt_or_ge ((macroStateSeq nba ms0 w htrans i).comp.rank p : ℕ) k
          with hlt | heq
        · -- rank p < k: the ψ-exact survivor of e*'s set has rank < k
          obtain ⟨s, hs_set, hs_rank⟩ := psi_survivor_rank_exact nba
            (macroStateSeq nba ms0 w htrans i).comp (w i) k hdom_eq p hlt
          have hs_set' : ((prune ps_i).slice.get s).s = e_star.s := by
            rw [hs_set, hq]
          have h_gt_s := h_gt _ (List.getElem_mem s.isLt) hs_set'
          have hbridge : ((prune (step nba
              (macroStateSeq nba ms0 w htrans i).comp (w i))).slice[s.val]'s.isLt).r =
              ((prune (step nba
                (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.get s).r := rfl
          omega
        · -- rank p = k: p = j₀ by rank injectivity, so e*'s set =
          -- e_k's set, which is empty — contradicting hne_star
          have hrp : ((macroStateSeq nba ms0 w htrans i).comp.rank p : ℕ) = k :=
            by omega
          have hp_j0 : p = j₀ :=
            (macroStateSeq nba ms0 w htrans i).comp.rank_injective
              (Fin.ext (by rw [hrp]; exact (hj₀r.symm.trans hr_k).symm))
          rw [hp_j0] at hq
          have h_star_empty : e_star.s = e_k.s := by rw [hq, hj₀s]
          rw [h_star_empty] at hne_star
          exact h_empty hne_star
      -- The absorber contradiction (k-never-red positional engine): if
      -- e_k's index exceeds e*'s index and every entry strictly between
      -- them is empty, then a survivor of e*'s set has pruned rank ≤ k
      -- (the held e* absorbs k into its trailing block), contradicting
      -- h_gt. Hence: either e_k precedes e*, or some entry strictly
      -- between them is nonempty.
      have h_absorb : ∀ (nE nK : ℕ),
          (hnE : nE < (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)).length) →
          (hnK : nK < (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)).length) →
          (hlt : nE < nK) →
          ((step nba (macroStateSeq nba ms0 w htrans i).comp (w i))[nE]'hnE
              = e_star) →
          ((step nba (macroStateSeq nba ms0 w htrans i).comp (w i))[nK]'hnK
              = e_k) →
          (∀ m, nE < m → m < nK →
            ∀ hm : m < (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)).length,
              ¬ (((step nba (macroStateSeq nba ms0 w htrans i).comp (w i))[m]'hm).s.Nonempty)) →
          False := by
        intro nE nK hnE hnK hlt hgetE hgetK hbetween
        obtain ⟨s, hs_mem, hs_set, hs_r⟩ :=
          prune_survivor_le_of_empty_between
            (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) nE nK
            hnE hnK hlt (by rw [hgetE]; exact hne_star)
            (by rw [hgetK]; exact h_empty) hbetween
        have h_slice : (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice =
            (pruneWalk (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) none []
              (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
          simp only [prune]
        have hs_prune : s ∈ (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice := by
          rw [h_slice]
          exact List.mem_reverse.mpr hs_mem
        have hs_set' : s.s = e_star.s := by rw [hs_set, hgetE]
        have hgt := h_gt s hs_prune hs_set'
        have hrk : s.r ≤ k := by
          rw [hgetK, hr_k] at hs_r
          exact hs_r
        omega
      -- The positional split (absorber-backed): either the rank-k
      -- position is left of p, or a nonempty entry sits strictly
      -- between e*'s slot and e_k's slot (else the absorber gives a
      -- survivor of e*'s set with pruned rank ≤ k, contradicting h_gt).
      have hlen_step : (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)).length
          = 2 * (macroStateSeq nba ms0 w htrans i).comp.arity :=
        step_length nba (macroStateSeq nba ms0 w htrans i).comp (w i)
      have hj0lt : 2 * (j₀ : ℕ) + 1 < (step nba
          (macroStateSeq nba ms0 w htrans i).comp (w i)).length := by
        rw [hlen_step]; have := j₀.isLt; omega
      have hslotK : (step nba (macroStateSeq nba ms0 w htrans i).comp
          (w i))[2 * (j₀ : ℕ) + 1]'hj0lt = e_k := by
        cases e_k with
        | mk s r =>
          rw [(List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba
            (macroStateSeq nba ms0 w htrans i).comp (w i) j₀)).2, ← hj₀s, ← hj₀r]
      have hlcrc : ∀ q ∈ leftChild nba
          (macroStateSeq nba ms0 w htrans i).comp p (w i),
          q ∉ rightChild nba (macroStateSeq nba ms0 w htrans i).comp p (w i) := by
        intro q hq hr
        exact ((Set.mem_sdiff q).mp hr).2 hq.2
      have h_pos : j₀ < p ∨ ∃ m, 2 * (p : ℕ) < m ∧ m < 2 * (j₀ : ℕ) + 1 ∧
          ∃ (hm : m < (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i)).length),
            ((step nba (macroStateSeq nba ms0 w htrans i).comp (w i))[m]'hm).s.Nonempty := by
        rcases h_or with hLc | hRc
        · -- e* = the LC(p) entry (slot 2p): the disjointness rules
          -- out the RC slot (the run state would be in both children).
          have hslotE : (step nba
              (macroStateSeq nba ms0 w htrans i).comp (w i))[2 * (p : ℕ)]'(by
              rw [hlen_step]; have := p.isLt; omega) = e_star := by
            rcases h_slot with h | h
            · exact h
            · exfalso
              have hsetRC : rightChild nba
                  (macroStateSeq nba ms0 w htrans i).comp p (w i) = e_star.s := by
                rw [← congrArg PreEntry.s h,
                  (List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba
                    (macroStateSeq nba ms0 w htrans i).comp (w i) p)).2]
              exact hlcrc _ hLc (by rw [hsetRC]; exact h_rho_star)
          by_cases hj0p : j₀ < p
          · exact Or.inl hj0p
          · right
            by_contra hcon
            push_neg at hcon
            have hstarE : ((step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))[2 * (p : ℕ)]'(by
                rw [hlen_step]; have := p.isLt; omega)).s.Nonempty := by
              rw [hslotE]; exact hne_star
            have hkemptyE : ¬ ((step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))[2 * (j₀ : ℕ) + 1]'hj0lt).s.Nonempty := by
              rw [hslotK]; exact h_empty
            have hbetweenE : ∀ m, 2 * (p : ℕ) < m → m < 2 * (j₀ : ℕ) + 1 →
                ∀ (hm : m < (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i)).length),
                  ¬ ((step nba (macroStateSeq nba ms0 w htrans i).comp
                    (w i))[m]'hm).s.Nonempty := by
              intro m hm1 hm2 hmlen
              exact Set.not_nonempty_iff_eq_empty.mpr (hcon m hm1 hm2 hmlen)
            exact (h_absorb (2 * (p : ℕ)) (2 * (j₀ : ℕ) + 1)
              (by rw [hlen_step]; have := p.isLt; omega) hj0lt (by omega)
              hslotE hslotK
              (by
                intro m hm1 hm2 hmlen
                exact Set.not_nonempty_iff_eq_empty.mpr
                  (hcon m hm1 hm2 hmlen))).elim
        · -- e* = the RC(p) entry (slot 2p+1)
          have hslotE : (step nba
              (macroStateSeq nba ms0 w htrans i).comp (w i))[2 * (p : ℕ) + 1]'(by
              rw [hlen_step]; have := p.isLt; omega) = e_star := by
            rcases h_slot with h | h
            · exfalso
              have hsetLC : leftChild nba
                  (macroStateSeq nba ms0 w htrans i).comp p (w i) = e_star.s := by
                rw [← congrArg PreEntry.s h,
                  (List.getElem?_eq_some_iff.mp (step_getElem?_leftChild nba
                    (macroStateSeq nba ms0 w htrans i).comp (w i) p)).2]
              exact hlcrc _ (by rw [hsetLC]; exact h_rho_star) hRc
            · exact h
          rcases Nat.lt_trichotomy (j₀ : ℕ) (p : ℕ) with hj0p | hj0p | hj0p
          · exact Or.inl hj0p
          · -- j₀ = p: the slots coincide, so e_k = e* — contra
            -- nonempty/empty.
            exfalso
            have hfin : j₀ = p := Fin.ext hj0p
            subst hfin
            have hke : e_k = e_star := hslotK.symm.trans hslotE
            rw [hke] at h_empty
            exact h_empty hne_star
          · -- j₀ > p: the absorber contradicts h_gt
            right
            by_contra hcon
            push_neg at hcon
            exact (h_absorb (2 * (p : ℕ) + 1) (2 * (j₀ : ℕ) + 1)
              (by rw [hlen_step]; have := p.isLt; omega) hj0lt (by omega)
              hslotE hslotK
              (by
                intro m hm1 hm2 hmlen
                exact Set.not_nonempty_iff_eq_empty.mpr
                  (hcon m (by omega) hm2 hmlen))).elim
      -- The positional fact mᵢ > k (case I): j₀ < p puts the rank-k
      -- position left of pos_i, hence off pos_i's rightward chain, so
      -- the k-cut's boundary rank is not k.
      have h_mi_gt : j₀ < p →
          k < kcutLast k (profileAt nba w haccept ms0 hinit htrans i) := by
        intro hj0p
        have hge := h_step3_4 i hi
        have hne : kcutLast k (profileAt nba w haccept ms0 hinit htrans i) ≠ k := by
          intro heq
          have hmem : k ∈ rankProfile
              (macroStateSeq nba ms0 w htrans i).comp pos_i := by
            rw [show profileAt nba w haccept ms0 hinit htrans i
                = rankProfile (macroStateSeq nba ms0 w htrans i).comp pos_i from by
              unfold profileAt rankProfileOf
              rw [hidx_i]] at heq
            exact kcutLast_eq_mem hk0 heq
          obtain ⟨u, hu_rank, hu_ge⟩ :=
            rankProfile_mem_pos (macroStateSeq nba ms0 w htrans i).comp pos_i k hmem
          have huj : u = j₀ :=
            (macroStateSeq nba ms0 w htrans i).comp.rank_injective
              (Fin.ext (by rw [hu_rank]; exact (hj₀r.symm.trans hr_k).symm))
          rw [huj] at hu_ge
          have hcontra : (j₀ : ℕ) < (j₀ : ℕ) := by omega
          exact absurd hcontra (Nat.lt_irrefl _)
        exact lt_of_le_of_ne hge (Ne.symm hne)
      -- Fact (2): the new component's rank at the run state's new
      -- slot σ is at most α̃ − 1 where α̃ is that slot's pruned
      -- rank: the value k < α̃ is missing from the pruned ranks
      -- (k ∈ red), so the dense rerank drops.
      have h_rc_i1 := run_containment nba w haccept ms0 hinit htrans (i + 1)
      have h_rho_i1 : (acceptingRun nba w haccept (i + 1)) ∈
          ⋃ j, (macroStateSeq nba ms0 w htrans (i + 1)).comp.sets j := h_rc_i1
      rw [Set.mem_iUnion] at h_rho_i1
      obtain ⟨pos_i1, h_rho_i1⟩ := h_rho_i1
      obtain ⟨e_s, he_s_mem, he_s_s⟩ :=
        nonempty_entry_survives_prune
          (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) e_star
          he_star hne_star
      have h_rho_e_s : (acceptingRun nba w haccept (i + 1)) ∈ e_s.s := by
        rw [he_s_s]; exact h_rho_star
      have h_arity : (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity =
          (normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice).length := by
        show (macroTransitionMS nba (macroStateSeq nba ms0 w htrans i) (w i)
          (htrans i (macroStateSeq nba ms0 w htrans i))).comp.arity = _
        rfl
      have hlen_n : (pos_i1 : ℕ) < (prune (step nba
          (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.length := by
        have h1 := pos_i1.isLt
        have h2 := h_arity
        have h3 : (normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice).length =
          (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.length :=
          normalize_length _
        omega
      have hsets_i1 : (macroStateSeq nba ms0 w htrans (i + 1)).comp.sets pos_i1
          = ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice)[(pos_i1 : ℕ)]'(by
            have h1 := pos_i1.isLt
            have h2 := h_arity
            omega)).s := by
        simp only [macroStateSeq, macroTransition, msComponentTransition,
          preSliceToComponent_normalize, preSliceToComponent,
          List.get_eq_getElem, Fin.val_mk]
        rfl
      have h_rho_pruned : (acceptingRun nba w haccept (i + 1)) ∈
          ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice[(pos_i1 : ℕ)]'hlen_n).s := by
        rw [← normalize_get_s (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
          (w i))).slice (pos_i1 : ℕ) hlen_n]
        rw [← hsets_i1]
        exact h_rho_i1
      -- the e_s-slot and the σ-slot coincide (the survivors' sets are
      -- pairwise disjoint and both contain ρ(i+1))
      obtain ⟨n_s, hn_s, hn_s_eq⟩ := List.mem_iff_getElem.mp he_s_mem
      have hsame : n_s = (pos_i1 : ℕ) := by
        by_contra hne_slots
        have hpw := prune_slice_pairwise_disjoint
          (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))
          (step_pairwise_disjoint nba (macroStateSeq nba ms0 w htrans i).comp (w i))
        have hs_s : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice[n_s]'hn_s).s = e_s.s := by rw [hn_s_eq]
        rcases Nat.lt_or_ge n_s (pos_i1 : ℕ) with hlt | hge
        · have hd : Disjoint ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[n_s]'hn_s).s
            ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(pos_i1 : ℕ)]'hlen_n).s :=
            List.pairwise_iff_getElem.mp hpw n_s (pos_i1 : ℕ) hn_s hlen_n hlt
          exact absurd (hd.ne_of_mem (by rw [hs_s]; exact h_rho_e_s)
            h_rho_pruned) (fun h => h rfl)
        · have hd : Disjoint ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(pos_i1 : ℕ)]'hlen_n).s
            ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[n_s]'hn_s).s :=
            List.pairwise_iff_getElem.mp hpw (pos_i1 : ℕ) n_s hlen_n hn_s (by omega)
          exact absurd (hd.ne_of_mem h_rho_pruned
            (by rw [hs_s]; exact h_rho_e_s)) (fun h => h rfl)
      -- α̃ := the σ-slot's pruned rank = e_s's rank
      have h_alpha : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
          (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r
          = ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice[n_s]'hn_s).r := by
        subst hsame
        rfl
      have h_alpha_gt : k < ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
          (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r := by
        rw [h_alpha]
        exact h_gt _ (List.getElem_mem hn_s) (by rw [hn_s_eq, he_s_s])
      have h_ps_nodup : (((step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).map (·.r)).Nodup :=
        step_ranks_nodup_gen nba (macroStateSeq nba ms0 w htrans i).comp (w i)
      have h_pr_nodup : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.map (·.r)).Nodup :=
        prune_ranks_nodup _ h_ps_nodup
      have h_dist : ∀ (a b : ℕ) (ha : a < (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.length)
          (hb : b < (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.length), a ≠ b →
          ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice[a]'ha).r ≠ ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice[b]'hb).r := by
        intro a b ha hb hab hcon
        have hpw : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.map (·.r)).Pairwise (· ≠ ·) :=
          h_pr_nodup
        have hmap_len : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.map (·.r)).length = (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.length := by simp
        have hget_a : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.map (·.r))[a]'(by
            rw [hmap_len]; exact ha) =
            ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice[a]'ha).r := by
          simp only [List.getElem_map]
        have hget_b : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.map (·.r))[b]'(by
            rw [hmap_len]; exact hb) =
            ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice[b]'hb).r := by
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
      -- the drop: the new rank at σ ≤ α̃ − 1
      have h_drop := normalize_dense_rank_le_of_missing
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice
        h_dist (pos_i1 : ℕ) hlen_n
        ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r
        rfl k h_alpha_gt
        (by intro hmem; exact h_hat_not hmem)
      -- Fact (3): mᵢ₊₁ ≤ new-rank(σ) — the boundary rank is at most
      -- the profile's last element, which is the rank at σ.
      have h_idx_i1 : (macroStateSeq nba ms0 w htrans (i + 1)).comp.idxOf
          (acceptingRun nba w haccept (i + 1)) = some pos_i1 := by
        show (if h : ∃ j : Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity,
            acceptingRun nba w haccept (i + 1)
              ∈ (macroStateSeq nba ms0 w htrans (i + 1)).comp.sets j
            then some (Classical.choose h) else none) = some pos_i1
        have hwit : ∃ j : Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity,
            acceptingRun nba w haccept (i + 1)
              ∈ (macroStateSeq nba ms0 w htrans (i + 1)).comp.sets j :=
          ⟨pos_i1, h_rho_i1⟩
        rw [dif_pos hwit]
        apply congrArg
        exact (macroStateSeq nba ms0 w htrans (i + 1)).comp.idxOf_unique
          (Classical.choose_spec hwit) h_rho_i1
      have h_at_i1 : profileAt nba w haccept ms0 hinit htrans (i + 1)
          = rankProfile (macroStateSeq nba ms0 w htrans (i + 1)).comp pos_i1 := by
        unfold profileAt rankProfileOf
        rw [h_idx_i1]
      have h_fact3 : kcutLast k
          (profileAt nba w haccept ms0 hinit htrans (i + 1))
          ≤ ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ) := by
        rw [h_at_i1]
        refine kcutLast_le_of_forall_le _ ?_
        intro x hx
        have hinc := rankProfile_strictly_increasing
          (macroStateSeq nba ms0 w htrans (i + 1)).comp pos_i1
        have hlast := rankProfile_last
          (macroStateSeq nba ms0 w htrans (i + 1)).comp pos_i1
        have hx_le := pairwise_lt_le_getLast hinc x hx
        rw [hlast] at hx_le
        simpa using hx_le
      -- The k-cut stability transfers to the boundary ranks: mᵢ = mᵢ₊₁.
      have h_meq : kcutLast k (profileAt nba w haccept ms0 hinit htrans i)
          = kcutLast k
              (profileAt nba w haccept ms0 hinit htrans (i + 1)) := by
        have hs := hstable i hi
        rw [kcutLast, kcutLast, hs]
      -- Persistence route, ≥k exclusion: any c'-node strictly right of
      -- the new σ-node with rank ≤ mᵢ − 1 forces (via the landing
      -- engine) a chain node w with rank ≤ mᵢ − 1 onto the new σ-path;
      -- the boundary engine then excludes rank w ≥ k, so the landing
      -- witness has rank < k (the raw <k witness for the sub-case
      -- assembly below).
      have h_land_lt_k : ∀ v' : Fin
          (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity,
          ((pos_i1 : ℕ) < (v' : ℕ)) →
          ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank v' : ℕ)
            < kcutLast k (profileAt nba w haccept ms0 hinit htrans i) →
          ∃ z : Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity,
            ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank z : ℕ)
              ∈ rankProfile
                (macroStateSeq nba ms0 w htrans (i + 1)).comp pos_i1 ∧
            ((z : ℕ) ≤ (v' : ℕ)) ∧
            ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank z : ℕ) < k := by
        intro v' hv'_lt hv'_le
        have harity_pos : 1 ≤ (macroStateSeq nba ms0 w htrans
            (i + 1)).comp.arity := by
          have := pos_i1.isLt; omega
        have hfuel : (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity - 1 + 1
            = (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity := by omega
        -- the landing: the chain from the new σ-node reaches w ≤ v'
        obtain ⟨z, hz_mem, hz_le, hz_rank⟩ :=
          walkUp_landing (macroStateSeq nba ms0 w htrans (i + 1)).comp v'
            ((macroStateSeq nba ms0 w htrans (i + 1)).comp.arity - 1) pos_i1
            hv'_lt (by
              have h3 := h_fact3
              have hme := h_meq
              omega)
            (by have := v'.isLt; omega)
        rw [hfuel] at hz_mem
        have hmem_prof : ((macroStateSeq nba ms0 w htrans
            (i + 1)).comp.rank z : ℕ) ∈ rankProfile
            (macroStateSeq nba ms0 w htrans (i + 1)).comp pos_i1 := by
          rw [rankProfile, List.mem_reverse]
          exact hz_mem
        -- the ≥k case contradicts the boundary engine
        have hlt_cut : ((macroStateSeq nba ms0 w htrans
            (i + 1)).comp.rank z : ℕ)
            < kcutLast k (profileAt nba w haccept ms0 hinit htrans (i + 1)) := by
          rw [← h_meq]
          omega
        refine ⟨z, hmem_prof, hz_le, ?_⟩
        by_contra hge
        push_neg at hge
        have hlt_k := rankProfile_lt_kcutLast_lt_k
          (macroStateSeq nba ms0 w htrans (i + 1)).comp pos_i1 k
          ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank z : ℕ)
          hmem_prof (by rw [← h_at_i1]; exact hlt_cut)
        omega
      -- The rank-provenance endgame: B carries the boundary rank mᵢ;
      -- its pre-slice entry is RC(B) at slot 2B+1 with rank mᵢ.
      -- mᵢ lies on the old profile (the k-cut's last element).
      have h_mi_mem : kcutLast k (profileAt nba w haccept ms0 hinit htrans i)
          ∈ kcut k (profileAt nba w haccept ms0 hinit htrans i) := by
        rw [kcutLast]
        cases hgl : (kcut k (profileAt nba w haccept ms0 hinit htrans i)).getLast? with
        | none =>
          exfalso
          have hge := h_step3_4 i hi
          rw [kcutLast, hgl] at hge
          simp at hge
          exact hk0 (by omega)
        | some x =>
          exact List.mem_of_getLast? hgl
      have h_mi_prof : kcutLast k (profileAt nba w haccept ms0 hinit htrans i)
          ∈ profileAt nba w haccept ms0 hinit htrans i :=
        kcut_subset_self _ _ _ h_mi_mem
      have h_at' : profileAt nba w haccept ms0 hinit htrans i
          = rankProfile (macroStateSeq nba ms0 w htrans i).comp pos_i := by
        unfold profileAt rankProfileOf
        rw [hidx_i]
      obtain ⟨B, hB_rank, hB_ge⟩ := rankProfile_mem_pos
        (macroStateSeq nba ms0 w htrans i).comp pos_i _
        (by rw [← h_at']; exact h_mi_prof)
      -- the mᵢ-entry: slot 2B+1 of the pre-slice, rank mᵢ
      obtain ⟨hB_slot_lt, hB_entry⟩ := List.getElem?_eq_some_iff.mp
        (step_getElem?_rightChild nba (macroStateSeq nba ms0 w htrans i).comp
          (w i) B)
      have hB_r : ((step nba (macroStateSeq nba ms0 w htrans i).comp
          (w i))[2*(B:ℕ)+1]'hB_slot_lt).r
          = kcutLast k (profileAt nba w haccept ms0 hinit htrans i) := by
        rw [hB_entry]; exact hB_rank
      -- restated drop bound with the canonical getElem proofs
      have hn_n : (pos_i1 : ℕ) < (normalize (prune (step nba
          (macroStateSeq nba ms0 w htrans i).comp (w i))).slice).length := by
        have h1 := pos_i1.isLt
        have h2 := h_arity
        have h3 : (normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice).length =
          (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).slice.length :=
          normalize_length _
        omega
      have h_drop' : ((normalize (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice)[(pos_i1 : ℕ)]'hn_n).r
          ≤ ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r - 1 := h_drop
      have hrank_c : ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ)
          = ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice)[(pos_i1 : ℕ)]'hn_n).r := by
        simp only [macroStateSeq, macroTransition, msComponentTransition,
          preSliceToComponent_normalize, preSliceToComponent,
          List.get_eq_getElem, Fin.val_mk]
        rfl
      -- Case 2 (rank-provenance): the mᵢ-entry empty ∧ all entries
      -- strictly between e*'s slot and 2B+1 empty ⟹ α̃ ≤ mᵢ ⟹ contra.
      have h_case2 : ∀ nE : ℕ, (hnE : nE < (step nba
          (macroStateSeq nba ms0 w htrans i).comp (w i)).length) →
          (hnEj : nE < 2*(B:ℕ)+1) →
          ((step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))[nE]'hnE) = e_star →
          (∀ m, nE < m → m < 2*(B:ℕ)+1 → ∀ hm : m < (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i)).length,
            ¬ (((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[m]'hm).s.Nonempty)) →
          ¬ (((step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))[2*(B:ℕ)+1]'hB_slot_lt).s.Nonempty) →
          False := by
        intro nE hnE hnEj hgetE hbetween hemptyB
        obtain ⟨s, hs_mem, hs_set, hs_rle⟩ :=
          prune_survivor_le_of_empty_between
            (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) nE
            (2*(B:ℕ)+1) hnE hB_slot_lt hnEj
            (by rw [hgetE]; exact hne_star) hemptyB hbetween
        rw [hgetE] at hs_set
        have h_slice : (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice =
            (pruneWalk (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) none []
              (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
          simp only [prune]
        have hs_prune : s ∈ (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice := by
          rw [h_slice]; exact List.mem_reverse.mpr hs_mem
        obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp hs_prune
        -- s is the σ-slot's survivor (same set, pairwise disjointness)
        have hsame2 : nE2 = (pos_i1 : ℕ) := by
          by_contra hne_slots
          have hpw := prune_slice_pairwise_disjoint
            (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))
            (step_pairwise_disjoint nba (macroStateSeq nba ms0 w htrans i).comp (w i))
          have hs_s : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[nE2]'hnE2).s = e_star.s := by
            rw [hnE2_eq]; exact hs_set
          rcases Nat.lt_or_ge nE2 (pos_i1 : ℕ) with hlt | hge
          · have hd := List.pairwise_iff_getElem.mp hpw nE2 (pos_i1 : ℕ)
              hnE2 hlen_n hlt
            exact absurd (hd.ne_of_mem (by rw [hs_s]; exact h_rho_star)
              h_rho_pruned) (fun h => h rfl)
          · have hd := List.pairwise_iff_getElem.mp hpw (pos_i1 : ℕ) nE2
              hlen_n hnE2 (by omega)
            exact absurd (hd.ne_of_mem h_rho_pruned
              (by rw [hs_s]; exact h_rho_star)) (fun h => h rfl)
        have halpha_le : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r
            ≤ kcutLast k (profileAt nba w haccept ms0 hinit htrans i) := by
          have h1 : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r
              = ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))).slice[nE2]'hnE2).r := by
            subst hsame2
            rfl
          rw [h1, hnE2_eq]
          exact hs_rle.trans hB_r.le
        have h3 := h_fact3
        have hme := h_meq
        have hdr := h_drop'
        have hrc := hrank_c
        omega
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
      have h_res : ∀ (v' : Fin
          (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity),
          ((pos_i1 : ℕ) < (v' : ℕ)) →
          ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank v' : ℕ)
            < kcutLast k (profileAt nba w haccept ms0 hinit htrans i) →
          ∀ t : ℕ, (ht : t < (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i)).length) → (htle : t ≤ 2*(B:ℕ)+1) →
          (htne : ((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[t]'ht).s.Nonempty) →
          (hv'lt : (v' : ℕ) < (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice.length) →
          (hset : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(v' : ℕ)]'hv'lt).s =
            ((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[t]'ht).s) →
          False := by
        intro v' hv'gt hv'rk t ht htle htne hv'lt hset
        have hps_disj := step_pairwise_disjoint nba
          (macroStateSeq nba ms0 w htrans i).comp (w i)
        have hdom_i : k ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).domRank := hdom_ev i (by omega)
        have hfz := hfrozen_ev i (by omega)
        -- (0) every value < k occurs as a pruned raw (frozen surjectivity):
        --     arity ≥ k (hfrozen), the rank values fill [0, arity)
        --     (macroStateSeq_rank_surjective), and each rank value < k
        --     survives exactly (rc_survives_position_exact).
        have h_arity_ge : k ≤ (macroStateSeq nba ms0 w htrans i).comp.arity := by
          obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          subst hi'
          rw [macroStateSeq_succ nba ms0 w htrans i']
          have haeq : (macroTransitionMS nba (macroStateSeq nba ms0 w htrans i')
              (w i') (htrans i' (macroStateSeq nba ms0 w htrans i'))).comp.arity
              = (normalize (prune (step nba (macroStateSeq nba ms0 w htrans i').comp
                (w i'))).slice).length := rfl
          rw [haeq]
          have h1 := hfrozen_ev i' (by omega)
          have h2 : ((prune (step nba (macroStateSeq nba ms0 w htrans i').comp
              (w i'))).slice.filter (fun e => e.r < k)).length
              ≤ (prune (step nba (macroStateSeq nba ms0 w htrans i').comp
                (w i'))).slice.length :=
            List.length_filter_le _ _
          have h3 := normalize_length (prune (step nba
            (macroStateSeq nba ms0 w htrans i').comp (w i'))).slice
          omega
        have h_val : ∀ v : ℕ, v < k →
            v ∈ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice.map (·.r) := by
          intro v hv
          obtain ⟨j, hj⟩ := macroStateSeq_rank_surj_succ nba ms0 w htrans i
            (by omega : 1 ≤ i) v
            (by have h1 := h_arity_ge; have h2 := h_arity; omega)
          obtain ⟨idx, hidx, hidx_s, hidx_r⟩ :=
            rc_survives_position_exact nba
              (macroStateSeq nba ms0 w htrans i).comp (w i) k j hdom_i
              (by rw [hj]; exact hv)
          exact List.mem_map.mpr
            ⟨(prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[idx]'hidx, List.getElem_mem hidx,
            hidx_r.trans hj⟩
        -- (1) the landing
        obtain ⟨z, hz_mem, hz_le, hz_rk⟩ := h_land_lt_k v' hv'gt hv'rk
        have hz_len : (z : ℕ) < (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice.length := by
          have h1 := z.isLt
          have h2 := h_arity
          have h3 := normalize_length (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice
          omega
        have hz_nlen : (z : ℕ) < (normalize (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice).length := by
          have h1 := z.isLt
          have h2 := h_arity
          have h3 := normalize_length (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice
          omega
        have hrank_z : ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank z : ℕ)
            = ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))).slice)[(z : ℕ)]'hz_nlen).r := by
          simp only [macroStateSeq, macroTransition, msComponentTransition,
            preSliceToComponent_normalize, preSliceToComponent,
            List.get_eq_getElem, Fin.val_mk]
          rfl
        -- (2) z's consolidated raw is < k and EQUALS the dense rank
        have hz_raw_lt : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice[(z : ℕ)]'hz_len).r < k := by
          by_contra hcon
          have h1 : k ≤ ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(z : ℕ)]'hz_len).r := Nat.not_lt.mp hcon
          have h2 := normalize_dense_rank_ge_of_frozen (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice k (z : ℕ) hz_len h1 hfz
          rw [← hrank_z] at h2
          omega
        have hz_dense : ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice)[(z : ℕ)]'hz_nlen).r
            = ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(z : ℕ)]'hz_len).r := by
          have hkey := normalize_dense_rank_eq_of_lt_k (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice h_dist k hfz
            h_val (z : ℕ) hz_len hz_raw_lt
          convert hkey using 2 <;> rfl
        -- (3) provenance: the raw comes from a nonempty step entry e
        have hz_r_mem : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice[(z : ℕ)]'hz_len).r
            ∈ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice.map (·.r) :=
          List.mem_map.mpr ⟨_, List.getElem_mem hz_len, rfl⟩
        have htrack := consolidated_rank_tracking
          (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) _ hz_r_mem
        rcases htrack with h_rae | ⟨e, he_mem, he_ne, he_r⟩
        · exfalso
          have h_green : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(z : ℕ)]'hz_len).r
              ∈ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))).green :=
            (green_iff_in_slice_and_ranksAtEmpty (step nba
              (macroStateSeq nba ms0 w htrans i).comp (w i)) _).mpr
              ⟨hz_r_mem, h_rae⟩
          have hdom := domRank_le_of_green (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i)) _ h_green
          omega
        -- (4) e is RC(j_z)'s entry with (c_i.rank j_z) = e.r
        have her : e.r < k := by rw [he_r]; exact hz_raw_lt
        have he_pool : e.r < (macroStateSeq nba ms0 w htrans i).poolSize := by
          have h2 := hpool_le; omega
        obtain ⟨j_z, hjz_s, hjz_r⟩ := step_rank_lt_poolSize_is_rightChild nba
          (macroStateSeq nba ms0 w htrans i).comp (w i) e he_mem he_pool
        -- (5) e survives exactly; its survivor has z's raw ⟹ z's slot
        have hstep_uniq : ∀ e' ∈ (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i)), e'.s = e.s → e'.r = e.r :=
          fun e' he' hs' => step_rank_eq_of_set_eq nba
            (macroStateSeq nba ms0 w htrans i).comp (w i) e e' he_mem he' hs' he_ne
        obtain ⟨ez, hez_mem, hez_set, hez_r⟩ :=
          prune_preserves_low_rank_nonempty (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i)) e he_mem he_ne
            hstep_uniq (by have h1 := her; have h2 := hdom_i; omega)
        obtain ⟨ezn, hezn, hezn_eq⟩ := List.mem_iff_getElem.mp hez_mem
        have hez_len : ezn < (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice.length := hezn
        have h_same_raw : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice[ezn]'hez_len).r
            = ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(z : ℕ)]'hz_len).r := by
          have h1 : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[ezn]'hez_len).r = e.r := by
            rw [hezn_eq]; exact hez_r
          rw [h1, he_r]
        have hez_eq : ezn = (z : ℕ) := by
          by_contra hne
          exact h_dist ezn (z : ℕ) hez_len hz_len hne h_same_raw
        subst hez_eq
        have hz_set : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice[(z : ℕ)]'hz_len).s
          = rightChild nba (macroStateSeq nba ms0 w htrans i).comp j_z (w i) := by
          have h1 : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(z : ℕ)]'hz_len).s = e.s := by
            rw [hezn_eq]
            exact hez_set
          rw [h1, hjz_s]
        -- (6) j_z's rank = z's dense rank = z's raw, hence on the OLD profile
        have hjz_rank : ((macroStateSeq nba ms0 w htrans i).comp.rank j_z : ℕ)
            = ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank z : ℕ) := by
          rw [← hjz_r, he_r, ← hz_dense, ← hrank_z]
        have hz_in_cut : ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank z : ℕ)
            ∈ kcut k (rankProfile
              (macroStateSeq nba ms0 w htrans (i + 1)).comp pos_i1) :=
          kcut_mem_lt
            (rankProfile_strictly_increasing
              (macroStateSeq nba ms0 w htrans (i + 1)).comp pos_i1) hz_mem hz_rk
        have hcut_eq : kcut k (profileAt nba w haccept ms0 hinit htrans (i + 1))
            = kcut k (profileAt nba w haccept ms0 hinit htrans i) := (hstable i hi).symm
        have hjz_prof : ((macroStateSeq nba ms0 w htrans i).comp.rank j_z : ℕ)
            ∈ rankProfile (macroStateSeq nba ms0 w htrans i).comp pos_i := by
          have h1 : ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank z : ℕ)
              ∈ kcut k (profileAt nba w haccept ms0 hinit htrans i) := by
            rw [← hcut_eq, h_at_i1]
            exact hz_in_cut
          rw [h_at', ← hjz_rank] at h1
          exact kcut_subset_self k _ _ h1
        -- (7) j_z lies root-side of B: index j_z > B
        have hjz_lt_k : (macroStateSeq nba ms0 w htrans i).comp.rank j_z < k := by
          rw [hjz_rank]; exact hz_rk
        have hjz_gt_B : (B : ℕ) < (j_z : ℕ) := by
          obtain ⟨restB, hrestB⟩ := rankProfile_prefix_of_mem
            (macroStateSeq nba ms0 w htrans i).comp (i := pos_i) (u := B)
            (by rw [hB_rank, ← h_at']; exact h_mi_prof)
          obtain ⟨restz, hrestz⟩ := rankProfile_prefix_of_mem
            (macroStateSeq nba ms0 w htrans i).comp (i := pos_i) (u := j_z)
            hjz_prof
          have hlastB := rankProfile_last (macroStateSeq nba ms0 w htrans i).comp B
          have hlastz := rankProfile_last (macroStateSeq nba ms0 w htrans i).comp j_z
          rcases Nat.le_total (rankProfile (macroStateSeq nba ms0 w htrans i).comp B).length
            (rankProfile (macroStateSeq nba ms0 w htrans i).comp j_z).length
            with hlen | hlen
          · -- rp B is a prefix of rp j_z: B's rank sits in rp j_z, whose
            -- elements are all ≤ rank j_z < k ≤ m = rank B — contra
            exfalso
            have h1 : (rankProfile (macroStateSeq nba ms0 w htrans i).comp j_z
                ++ restz).take (rankProfile (macroStateSeq nba ms0 w htrans i).comp B).length
                = rankProfile (macroStateSeq nba ms0 w htrans i).comp B := by
              rw [← hrestz, hrestB, List.take_append_of_le_length (Nat.le_refl _),
                List.take_length]
            have hpfx : rankProfile (macroStateSeq nba ms0 w htrans i).comp B
                <+: rankProfile (macroStateSeq nba ms0 w htrans i).comp j_z := by
              rw [← h1, List.take_append_of_le_length hlen]
              exact List.take_prefix _ _
            obtain ⟨t', ht'⟩ := hpfx
            have hmemB : ((macroStateSeq nba ms0 w htrans i).comp.rank B : ℕ)
                ∈ rankProfile (macroStateSeq nba ms0 w htrans i).comp B :=
              List.mem_of_getLast? hlastB
            have hmemB' : ((macroStateSeq nba ms0 w htrans i).comp.rank B : ℕ)
                ∈ rankProfile (macroStateSeq nba ms0 w htrans i).comp j_z := by
              rw [← ht']; exact List.mem_append_left _ hmemB
            have hmemB'' : ((macroStateSeq nba ms0 w htrans i).comp.rank B : ℕ)
                ∈ walkUp (macroStateSeq nba ms0 w htrans i).comp
                  (macroStateSeq nba ms0 w htrans i).comp.arity j_z := by
              simp only [rankProfile, List.mem_reverse] at hmemB'
              exact hmemB'
            have hle := walkUp_rank_le_head (macroStateSeq nba ms0 w htrans i).comp
              (macroStateSeq nba ms0 w htrans i).comp.arity j_z _ hmemB''
            rw [hB_rank] at hle
            have h1 := hjz_lt_k
            have h2 := h_step3_4 i hi
            omega
          · -- rp j_z is a prefix of rp B: j_z is on B's chain, hence
            -- B ≤ j_z; ranks differ so the inequality is strict
            have h1 : (rankProfile (macroStateSeq nba ms0 w htrans i).comp B
                ++ restB).take (rankProfile (macroStateSeq nba ms0 w htrans i).comp j_z).length
                = rankProfile (macroStateSeq nba ms0 w htrans i).comp j_z := by
              rw [← hrestB, hrestz, List.take_append_of_le_length (Nat.le_refl _),
                List.take_length]
            have hpfx : rankProfile (macroStateSeq nba ms0 w htrans i).comp j_z
                <+: rankProfile (macroStateSeq nba ms0 w htrans i).comp B := by
              rw [← h1, List.take_append_of_le_length hlen]
              exact List.take_prefix _ _
            obtain ⟨t', ht'⟩ := hpfx
            have hmemz : ((macroStateSeq nba ms0 w htrans i).comp.rank j_z : ℕ)
                ∈ rankProfile (macroStateSeq nba ms0 w htrans i).comp j_z :=
              List.mem_of_getLast? hlastz
            have hmemz' : ((macroStateSeq nba ms0 w htrans i).comp.rank j_z : ℕ)
                ∈ rankProfile (macroStateSeq nba ms0 w htrans i).comp B := by
              rw [← ht']; exact List.mem_append_left _ hmemz
            have hmemz'' : ((macroStateSeq nba ms0 w htrans i).comp.rank j_z : ℕ)
                ∈ walkUp (macroStateSeq nba ms0 w htrans i).comp
                  (macroStateSeq nba ms0 w htrans i).comp.arity B := by
              simp only [rankProfile, List.mem_reverse] at hmemz'
              exact hmemz'
            obtain ⟨u, hu_rk, hu_ge⟩ := walkUp_mem_rank_pos
              (macroStateSeq nba ms0 w htrans i).comp
              (macroStateSeq nba ms0 w htrans i).comp.arity B _ hmemz''
            have hueq : u = j_z :=
              (macroStateSeq nba ms0 w htrans i).comp.rank_injective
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
        -- (8) the slot order: z's slot = σ(2 j_z+1) > σ(t) = v′ — contra
        have hjz21 : 2*(j_z:ℕ)+1 < (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i)).length := by
          obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp
            (step_getElem?_rightChild nba (macroStateSeq nba ms0 w htrans i).comp
              (w i) j_z)
          exact hbound
        obtain ⟨hB2, hB2get⟩ := List.getElem?_eq_some_iff.mp
          (step_getElem?_rightChild nba (macroStateSeq nba ms0 w htrans i).comp
            (w i) j_z)
        have hfull : ((step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))[2*(j_z:ℕ)+1]'hjz21 : PreEntry Q) =
          ((step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))[2*(j_z:ℕ)+1]'hB2 : PreEntry Q) := rfl
        have hent_s : ((step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))[2*(j_z:ℕ)+1]'hjz21).s
          = rightChild nba (macroStateSeq nba ms0 w htrans i).comp j_z (w i) := by
          rw [hfull, hB2get]
        have hne21 : ((step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))[2*(j_z:ℕ)+1]'hjz21).s.Nonempty := by
          rw [hent_s]
          have hmem : (⟨rightChild nba (macroStateSeq nba ms0 w htrans i).comp j_z
              (w i), (macroStateSeq nba ms0 w htrans i).comp.rank j_z⟩ :
              PreEntry Q) ∈ (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) :=
            rightChild_rank_is_original nba (macroStateSeq nba ms0 w htrans i).comp
              j_z (w i)
          exact nonempty_of_rank_lt_domRank _ _ hmem
            (by rw [hjz_rank]; exact hz_rk.trans_le hdom_i)
        have hz_slot : (z : ℕ) =
            List.length (List.filter (fun e : PreEntry Q => e.s.Nonempty)
              ((step nba (macroStateSeq nba ms0 w htrans i).comp (w i)).take
                (2*(j_z:ℕ)+1))) :=
          prune_slice_slot_eq_filter_count
            (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) hps_disj
            (2*(j_z:ℕ)+1) hjz21 hne21 (z : ℕ) hz_len
            (hz_set.trans hent_s.symm)
        have hv_slot : (v' : ℕ) =
            List.length (List.filter (fun e : PreEntry Q => e.s.Nonempty)
              ((step nba (macroStateSeq nba ms0 w htrans i).comp (w i)).take t)) :=
          prune_slice_slot_eq_filter_count
            (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) hps_disj
            t ht htne (v' : ℕ) hv'lt hset
        have hσ := filter_nonempty_position_lt
          (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))
          t (2*(j_z:ℕ)+1) ht hjz21 (by omega) htne
        rw [← hz_slot, ← hv_slot] at hσ
        omega
      -- The case-3 residual (the mᵢ-entry is empty): the rank relocates
      -- onto the closest nonempty strictly between e*'s slot lo and
      -- 2B+1; that entry's survivor is the v′ for h_res.
      have h_res3 : ∀ lo : ℕ, lo < 2*(B:ℕ)+1 →
          (∃ hlo' : lo < (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i)).length,
            ((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[lo]'hlo') = e_star) →
          ¬(((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[2*(B:ℕ)+1]'hB_slot_lt).s.Nonempty) →
          (∃ m, lo < m ∧ m < 2*(B:ℕ)+1 ∧ ∃ hm : m <
            (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i)).length,
            ((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[m]'hm).s.Nonempty) → False := by
        intro lo hlo hlo_star hj_empty hbet
        -- the largest nonempty slot strictly between lo and 2B+1:
        -- descend from 2B; the first nonempty from the top is the max.
        have hdesc : ∀ k₀ : ℕ, k₀ ≤ 2*(B:ℕ) →
            (∃ m, lo < m ∧ m ≤ k₀ ∧ ∃ hm : m <
                (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i)).length,
              ((step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))[m]'hm).s.Nonempty) →
            ∃ m, lo < m ∧ m ≤ k₀ ∧
              (∃ hm : m < (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i)).length,
                ((step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))[m]'hm).s.Nonempty) ∧
              (∀ m', m < m' → m' ≤ k₀ → ∀ hm' : m' <
                  (step nba (macroStateSeq nba ms0 w htrans i).comp
                    (w i)).length,
                ¬(((step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))[m']'hm').s.Nonempty)) := by
          intro k₀
          induction k₀ with
          | zero => intro _ hex; obtain ⟨m, hm1, hm2, _, _⟩ := hex; omega
          | succ k₁ ih =>
            intro hk₁ hex
            have hk1L : k₁ + 1 < (step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i)).length := by
              rw [hlen_step]; have := B.isLt; omega
            by_cases htop : ∃ hm : k₁ + 1 <
                (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i)).length,
              ((step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))[k₁+1]'hm).s.Nonempty
            · refine ⟨k₁+1, ?_, by omega, htop, ?_⟩
              · obtain ⟨mm, hmm1, hmm2, _, _⟩ := hex; omega
              · intro m' hm'1 hm'2 hm'len hcon
                omega
            · obtain ⟨mm, hmm1, hmm2, hmm3⟩ := hex
              have hmm2' : mm ≤ k₁ := by
                rcases Nat.lt_or_ge mm (k₁+1) with hlt' | hge'
                · omega
                · have heq'' : mm = k₁ + 1 := by omega
                  subst heq''
                  exact absurd hmm3 htop
              obtain ⟨m'', hm1'', hm2'', hm3'', hm4''⟩ := ih (by omega)
                ⟨mm, hmm1, hmm2', hmm3⟩
              refine ⟨m'', hm1'', by omega, hm3'', ?_⟩
              intro m' hm'1 hm'2 hm'len hcon
              rcases Nat.lt_or_ge m' (k₁+1) with hlt' | hge'
              · exact hm4'' m' hm'1 (by omega) hm'len hcon
              · have heq' : m' = k₁ + 1 := by omega
                subst heq'
                exact htop ⟨hm'len, hcon⟩
        obtain ⟨m, hm1, hm2, ⟨hm, hmne⟩, hmaxi⟩ := hdesc (2*(B:ℕ)) (by omega)
          (by obtain ⟨m₀, hm01, hm02, hm03⟩ := hbet
              exact ⟨m₀, hm01, by omega, hm03⟩)
        -- the absorber: the m-entry's survivor has rank ≤ mᵢ
        obtain ⟨s, hs_mem, hs_set, hs_rle⟩ :=
          prune_survivor_le_of_empty_between
            (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) m
            (2*(B:ℕ)+1) hm hB_slot_lt (by omega) hmne hj_empty
            (by intro m'' hm''1 hm''2 hm''len hcon
                exact hmaxi m'' hm''1 (by omega) hm''len hcon)
        have h_slice : (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice =
            (pruneWalk (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) none []
              (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
          simp only [prune]
        have hs_prune : s ∈ (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
            (w i))).slice := by
          rw [h_slice]; exact List.mem_reverse.mpr hs_mem
        obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp hs_prune
        have hv''_gt : (pos_i1 : ℕ) < v'' := by
          have hstep_disj := step_pairwise_disjoint nba
            (macroStateSeq nba ms0 w htrans i).comp (w i)
          have hps_star : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(pos_i1 : ℕ)]'hlen_n).s = e_star.s := by
            subst hsame
            have hpe : hn_s = hlen_n := Subsingleton.elim _ _
            rw [hpe] at hn_s_eq
            rw [hn_s_eq]
            exact he_s_s
          obtain ⟨hlo'', hlo_get⟩ := hlo_star
          have hv''_set : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[v'']'hv''_lt).s =
            ((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[m]'hm).s := by
            rw [hv''_eq]; exact hs_set
          exact prune_survivor_index_lt
            (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) hstep_disj
            hlo'' hm (by omega) (by rw [hlo_get]; exact hne_star) hmne
            hlen_n hv''_lt (by rw [hps_star, hlo_get]) hv''_set
        have hv''_arity : v'' <
            (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity := by
          have h1 := h_arity
          have h2 := normalize_length (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice
          omega
        have hv''_n : v'' < (normalize (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice).length := by
          have h2 := normalize_length (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice
          omega
        have hrank_v : ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank
            (⟨v'', hv''_arity⟩ :
              Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity) : ℕ)
            = ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))).slice)[v'']'hv''_n).r := by
          simp only [macroStateSeq, macroTransition, msComponentTransition,
            preSliceToComponent_normalize, preSliceToComponent,
            List.get_eq_getElem, Fin.val_mk]
          rfl
        have hs_rle' : s.r ≤ kcutLast k (profileAt nba w haccept ms0 hinit
            htrans i) := by
          have h1 := hs_rle
          have h2 := hB_r
          omega
        have hv'rk : ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank
            (⟨v'', hv''_arity⟩ :
              Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity) : ℕ)
            < kcutLast k (profileAt nba w haccept ms0 hinit htrans i) := by
          rw [hrank_v]
          have heq : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[v'']'hv''_lt).r = s.r := by rw [hv''_eq]
          rcases Nat.lt_or_ge s.r
              (kcutLast k (profileAt nba w haccept ms0 hinit htrans i)) with hlt | hge
          · have h1 : ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))).slice)[v'']'hv''_n).r
                ≤ ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))).slice[v'']'hv''_lt).r :=
              normalize_dense_rank_le (prune (step nba
                (macroStateSeq nba ms0 w htrans i).comp (w i))).slice v'' hv''_lt
                h_dist
            omega
          · -- s.r = mᵢ. If mᵢ > k: the drop engine (k ∈ pruned ranks is
            -- missing, h_hat_not) gives ≤ s.r − 1 < mᵢ. If mᵢ = k: the
            -- survivor's pruned rank IS k — contra h_hat_not directly.
            have hs_eq : s.r = kcutLast k (profileAt nba w haccept ms0 hinit
                htrans i) := by omega
            rcases Nat.lt_or_ge k
                (kcutLast k (profileAt nba w haccept ms0 hinit htrans i))
              with hmik | hmike
            · have h2 := normalize_dense_rank_le_of_missing (prune (step nba
                  (macroStateSeq nba ms0 w htrans i).comp (w i))).slice h_dist
                  v'' hv''_lt s.r heq k (by omega) h_hat_not
              omega
            · have hsk : s.r = k := by
                have h3 := h_step3_4 i hi
                omega
              have hmem : k ∈ ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))).slice.map (·.r)) := by
                apply List.mem_map.mpr
                refine ⟨_, List.getElem_mem hv''_lt, ?_⟩
                rw [hv''_eq]
                exact hsk
              exact absurd hmem h_hat_not
        exact (h_res (⟨v'', hv''_arity⟩ :
          Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity) hv''_gt
        hv'rk m hm (by omega) hmne hv''_lt
        (by rw [hv''_eq]; exact hs_set)).elim
      -- The mᵢ-rank's holder case split (rank-provenance):
      by_cases hRCB : ((step nba (macroStateSeq nba ms0 w htrans i).comp
          (w i))[2*(B:ℕ)+1]'hB_slot_lt).s.Nonempty
      · -- case 1: the mᵢ-entry survives right of e*. Its survivor is
        -- the v′ for h_res: index v'', new rank < mᵢ (when mᵢ > k),
        -- position > pos_i1 (the pruned-index→slot order bridge).
        obtain ⟨e_v, he_v_mem, he_v_set, he_v_rle⟩ :=
          nonempty_entry_survives_prune_rank_le
            (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))
            ((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[2*(B:ℕ)+1]'hB_slot_lt)
            (List.getElem_mem hB_slot_lt) hRCB
        obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp he_v_mem
        have hv''_arity : v'' <
            (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity := by
          have h1 := h_arity
          have h2 := normalize_length (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice
          omega
        have hv''_n : v'' < (normalize (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice).length := by
          have h2 := normalize_length (prune (step nba
            (macroStateSeq nba ms0 w htrans i).comp (w i))).slice
          omega
        have hrank_v : ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank
            (⟨v'', hv''_arity⟩ :
              Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity) : ℕ)
            = ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))).slice)[v'']'hv''_n).r := by
          simp only [macroStateSeq, macroTransition, msComponentTransition,
            preSliceToComponent_normalize, preSliceToComponent,
            List.get_eq_getElem, Fin.val_mk]
          rfl
        have he_v_rle' : e_v.r ≤ kcutLast k (profileAt nba w haccept ms0 hinit
            htrans i) := by
          have h1 := he_v_rle
          have h2 := hB_r
          omega
        have hv'rk : ((macroStateSeq nba ms0 w htrans (i + 1)).comp.rank
            (⟨v'', hv''_arity⟩ :
              Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity) : ℕ)
            < kcutLast k (profileAt nba w haccept ms0 hinit htrans i) := by
          rw [hrank_v]
          have heq : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[v'']'hv''_lt).r = e_v.r := by rw [hv''_eq]
          rcases Nat.lt_or_ge k
              (kcutLast k (profileAt nba w haccept ms0 hinit htrans i))
            with hmik | hmike
          · rcases Nat.lt_or_ge e_v.r
              (kcutLast k (profileAt nba w haccept ms0 hinit htrans i)) with hlt | hge
            · have h1 : ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))).slice)[v'']'hv''_n).r
                  ≤ ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                    (w i))).slice[v'']'hv''_lt).r :=
                normalize_dense_rank_le (prune (step nba
                  (macroStateSeq nba ms0 w htrans i).comp (w i))).slice v'' hv''_lt
                  h_dist
              omega
            · have hr_eq : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))).slice[v'']'hv''_lt).r =
                kcutLast k (profileAt nba w haccept ms0 hinit htrans i) := by omega
              have h2 : ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))).slice)[v'']'hv''_n).r
                  ≤ kcutLast k (profileAt nba w haccept ms0 hinit htrans i) - 1 :=
                normalize_dense_rank_le_of_missing (prune (step nba
                  (macroStateSeq nba ms0 w htrans i).comp (w i))).slice h_dist v''
                  hv''_lt (kcutLast k (profileAt nba w haccept ms0 hinit htrans i))
                  hr_eq k hmik h_hat_not
              omega
          · -- mᵢ ≤ k, hence = k (h_step3_4): then B = j₀ by rank
            -- injectivity, so the mᵢ-entry is the rank-k entry, which
            -- rank_k_step_entry_empty makes empty — contra hRCB.
            have hmike_eq : kcutLast k (profileAt nba w haccept ms0 hinit
                htrans i) = k := by
              have hge := h_step3_4 i hi
              omega
            have hBj₀ : B = j₀ :=
              (macroStateSeq nba ms0 w htrans i).comp.rank_injective
                (Fin.ext (by have h1 := hB_rank; have h2 := hj₀r; omega))
            subst hBj₀
            have h_emptyB := rank_k_step_entry_empty nba
              (macroStateSeq nba ms0 w htrans i).comp (w i) k hdom_eq hk_red
              ((step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))[2*(B:ℕ)+1]'hB_slot_lt)
              (List.getElem_mem hB_slot_lt)
              (by rw [hB_r]; exact hmike_eq)
            exact (h_emptyB hRCB).elim
        have hv'ord : (pos_i1 : ℕ) < v'' := by
          have hstep_disj := step_pairwise_disjoint nba
            (macroStateSeq nba ms0 w htrans i).comp (w i)
          have hps_star : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[(pos_i1 : ℕ)]'hlen_n).s = e_star.s := by
            subst hsame
            have hpe : hn_s = hlen_n := Subsingleton.elim _ _
            rw [hpe] at hn_s_eq
            rw [hn_s_eq]
            exact he_s_s
          have hv''_set : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))).slice[v'']'hv''_lt).s =
            ((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[2*(B:ℕ)+1]'hB_slot_lt).s := by
            rw [hv''_eq]
            exact he_v_set
          rcases h_slot with hE | hE
          · exact prune_survivor_index_lt
              (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) hstep_disj
              h2p hB_slot_lt (by have h1 := hp_le; have h2 := hB_ge; omega)
              (by rw [hE]; exact hne_star) hRCB hlen_n hv''_lt
              (by rw [hps_star, hE]) hv''_set
          · rcases Nat.lt_or_ge (p : ℕ) (B : ℕ) with hpb | hpB
            · exact prune_survivor_index_lt
                (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) hstep_disj
                h2p1 hB_slot_lt (by omega)
                (by rw [hE]; exact hne_star) hRCB hlen_n hv''_lt
                (by rw [hps_star, hE]) hv''_set
            · -- p = B: e* = the mᵢ-entry itself; the skeleton chain kills
              have hpB_eq : (B : ℕ) = (p : ℕ) := by omega
              have hBp : B = p := Fin.ext hpB_eq
              subst hBp
              have he_r : e_star.r = kcutLast k (profileAt nba w haccept ms0 hinit
                  htrans i) := by
                rw [← hE]; exact hB_r
              obtain ⟨e_s2, he_s2_mem, he_s2_set, he_s2_rle⟩ :=
                nonempty_entry_survives_prune_rank_le
                  (step nba (macroStateSeq nba ms0 w htrans i).comp (w i)) e_star
                  he_star hne_star
              have hps2 : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r = e_s2.r := by
                have hstep_pair := prune_slice_pairwise_disjoint
                  (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))
                  hstep_disj
                obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp he_s2_mem
                have hsame2 : nE2 = (pos_i1 : ℕ) := by
                  by_contra hne_slots
                  have hs2 : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                      (w i))).slice[nE2]'hnE2).s = e_star.s := by
                    rw [hnE2_eq]; exact he_s2_set
                  rcases Nat.lt_or_ge nE2 (pos_i1 : ℕ) with hlt2 | hge2
                  · have hd := List.pairwise_iff_getElem.mp hstep_pair nE2
                      (pos_i1 : ℕ) hnE2 hlen_n hlt2
                    exact absurd (hd.ne_of_mem (by rw [hs2]; exact h_rho_star)
                      h_rho_pruned) (fun h => h rfl)
                  · have hd := List.pairwise_iff_getElem.mp hstep_pair (pos_i1 : ℕ)
                      nE2 hlen_n hnE2 (by omega)
                    exact absurd (hd.ne_of_mem h_rho_pruned
                      (by rw [hs2]; exact h_rho_star)) (fun h => h rfl)
                subst hsame2
                have hpe2 : hnE2 = hlen_n := Subsingleton.elim _ _
                rw [hpe2] at hnE2_eq
                rw [hnE2_eq]
              -- the skeleton chain: mᵢ ≤ α̃-new ≤ α̃-pruned − 1, while
              -- α̃-pruned = e_s2.r ≤ e*.r = mᵢ and α̃-pruned > k ≥ 0.
              have hchain1 : kcutLast k (profileAt nba w haccept ms0 hinit htrans i) ≤
                  ((normalize (prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                      (w i))).slice)[(pos_i1 : ℕ)]'hn_n).r := by
                have h1' := h_fact3
                rw [hrank_c] at h1'
                rw [h_meq]
                exact h1'
              have hchain2 : kcutLast k (profileAt nba w haccept ms0 hinit htrans i) ≤
                  ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                      (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r - 1 :=
                hchain1.trans h_drop'
              have hRpos : 0 < ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r :=
                Nat.lt_of_le_of_lt (Nat.zero_le _) h_alpha_gt
              have h8 : ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))).slice[(pos_i1 : ℕ)]'hlen_n).r ≤
                  kcutLast k (profileAt nba w haccept ms0 hinit htrans i) := by
                rw [hps2]
                exact le_trans he_s2_rle he_r.le
              have hcon : (kcutLast k (profileAt nba w haccept ms0 hinit htrans i)) <
                  (kcutLast k (profileAt nba w haccept ms0 hinit htrans i)) :=
                lt_of_le_of_lt hchain2
                  (lt_of_lt_of_le (Nat.sub_lt hRpos (by omega)) h8)
              exact absurd hcon (Nat.lt_irrefl _)
        exact (h_res (⟨v'', hv''_arity⟩ :
          Fin (macroStateSeq nba ms0 w htrans (i + 1)).comp.arity) hv'ord
        hv'rk (2*(B:ℕ)+1) hB_slot_lt (Nat.le_refl _)
        hRCB hv''_lt (by rw [hv''_eq]; exact he_v_set)).elim
      · -- the mᵢ-entry is empty: the rank relocates onto the closest
        -- nonempty left of 2B+1, which is ≥ e*'s slot.
        rcases h_slot with hE | hE
        · -- e* = LC(p), slot 2p (2p < 2B+1 always)
          by_cases hbet : ∃ m, 2*(p:ℕ) < m ∧ m < 2*(B:ℕ)+1 ∧
            ∃ hm : m < (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i)).length, ((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[m]'hm).s.Nonempty
          · -- case 3: the closest such nonempty's survivor = the v′
            exact (h_res3 (2*(p:ℕ))
              (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
              ⟨h2p, hE⟩ hRCB hbet).elim
          · -- case 2: α̃ ≤ mᵢ — the skeleton contradicts
            have hbet2 : ∀ m, 2*(p:ℕ) < m → m < 2*(B:ℕ)+1 → ∀ hm : m <
                (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i)).length,
                ¬ (((step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))[m]'hm).s.Nonempty) := by
              intro m hm1 hm2 hmlen hcon
              exact hbet ⟨m, hm1, hm2, hmlen, hcon⟩
            exact (h_case2 (2*(p:ℕ)) h2p (by omega) hE hbet2 hRCB).elim
        · -- e* = RC(p), slot 2p+1; p < B here (else e* = the mᵢ-entry,
          -- nonempty, contradicting hRCB)
          have hpb : (p : ℕ) < (B : ℕ) := by
            by_contra hcon
            push_neg at hcon
            have hpeq : (B : ℕ) = (p : ℕ) := by
              have h1 := hp_le
              have h2 := hB_ge
              omega
            have hE4 : ((step nba (macroStateSeq nba ms0 w htrans i).comp
                (w i))[2*(B:ℕ)+1]'hB_slot_lt) = e_star := by
              have hBp : B = p := Fin.ext hpeq
              subst hBp
              exact hE
            exact hRCB (by rw [hE4]; exact hne_star)
          by_cases hbet : ∃ m, 2*(p:ℕ)+1 < m ∧ m < 2*(B:ℕ)+1 ∧
            ∃ hm : m < (step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i)).length, ((step nba (macroStateSeq nba ms0 w htrans i).comp
              (w i))[m]'hm).s.Nonempty
          · -- case 3: the closest such nonempty's survivor = the v′
            exact (h_res3 (2*(p:ℕ)+1)
              (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
              ⟨h2p1, hE⟩ hRCB hbet).elim
          · -- case 2: α̃ ≤ mᵢ — the skeleton contradicts
            have hbet2 : ∀ m, 2*(p:ℕ)+1 < m → m < 2*(B:ℕ)+1 → ∀ hm : m <
                (step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i)).length,
                ¬ (((step nba (macroStateSeq nba ms0 w htrans i).comp
                  (w i))[m]'hm).s.Nonempty) := by
              intro m hm1 hm2 hmlen hcon
              exact hbet ⟨m, hm1, hm2, hmlen, hcon⟩
            exact (h_case2 (2*(p:ℕ)+1) h2p1 (by omega) hE hbet2 hRCB).elim

  have hgreen_pre : ∃ i₀', ∀ i ≥ i₀',
      ((prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).domRank = k →
        (prune (step nba (macroStateSeq nba ms0 w htrans i).comp (w i))).red ≠ ∅ →
        priority i = 2 * k) ∧
      (priority i ≠ 2 * k → priority i > 2 * k) := by
    refine ⟨i₀, fun i hi => ?_⟩
    let ps_i := step nba (macroStateSeq nba ms0 w htrans i).comp (w i)
    have hdom : k ≤ (prune ps_i).domRank := hdom_ev i (by omega)
    have h_kill_red := h_kill_red_gen i hi
    refine ⟨?_, ?_⟩
    · -- GOAL 1: domRank = k with some active rank (red ≠ ∅) → priority = 2k.
      intro hdomeq hredne
      by_cases hgreen : (prune ps_i).domRank ∈ (prune ps_i).green
      · unfold priority
        rw [priority_eq_2_domRank_of_green ps_i hgreen, hdomeq]
      · rcases red_or_A_empty_of_domRank_eq ps_i k hdomeq
            (by rw [← hdomeq]; exact hgreen) with hk_red | hAempty
        · exact (h_kill_red hdomeq hk_red).elim
        · obtain ⟨hgE, hrE, hk1⟩ := hAempty
          exact absurd hrE hredne
    · -- GOAL 2: after i₀, if priority ≠ 2k then priority > 2k.
      intro hne
      rw [show priority i = (prune ps_i).priority from rfl] at hne ⊢
      -- The A = ∅ case first: there domRank is the default 2|Q|+1, and the
      -- A = ∅ priority branch 2·(max img(α̂)+1)+1 exceeds 2·poolSize ≥ 2k
      -- (hpool_ev, since i ≥ i₀ ≥ N₂).
      by_cases hAe : (prune ps_i).green = ∅ ∧ (prune ps_i).red = ∅
      · have hprio_gt : 2 * (macroStateSeq nba ms0 w htrans i).poolSize
            < (prune ps_i).priority :=
          priority_gt_double_poolSize_of_A_empty nba
            (macroStateSeq nba ms0 w htrans i).comp (w i) hAe.1 hAe.2
        have hpool := hpool_ev i (by omega)
        omega
      · -- A ≠ ∅: the dominating rank is an active rank (min A ∈ A), hence a
        -- step rank < poolSize + arity ≤ 2|Q| — off the default.
        have hD : (prune ps_i).domRank < 2 * Fintype.card Q + 1 := by
          by_cases hG0 : (prune ps_i).green = ∅
          · -- green empty: red must be nonempty (else hAe is contradicted)
            have hRne : (prune ps_i).red.Nonempty := by
              by_contra hR0
              exact hAe ⟨hG0, Set.not_nonempty_iff_eq_empty.mp hR0⟩
            obtain ⟨v, hv⟩ := hRne
            have hvlt := active_rank_lt_step nba
              (macroStateSeq nba ms0 w htrans i).comp (w i) v (Or.inr hv)
            have hle := domRank_le_of_red ps_i v hv
            have hpc := macroStateSeq_poolSize_le_card nba ms0 w htrans i (by omega)
            have har := Component.arity_le_card
              (macroStateSeq nba ms0 w htrans i).comp
            omega
          · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hG0
            have hvlt := active_rank_lt_step nba
              (macroStateSeq nba ms0 w htrans i).comp (w i) v (Or.inl hv)
            have hle := domRank_le_of_green ps_i v hv
            have hpc := macroStateSeq_poolSize_le_card nba ms0 w htrans i (by omega)
            have har := Component.arity_le_card
              (macroStateSeq nba ms0 w htrans i).comp
            omega
        by_cases hdom_eq : (prune ps_i).domRank = k
        · -- domRank = k. If green: priority = 2*k (contradicts hne). If red: h_kill_red.
          by_cases hgreen : (prune ps_i).domRank ∈ (prune ps_i).green
          · -- Green: priority = 2*k, contradicting hne
            exfalso
            have hprio : priority i = 2 * k := by
              unfold priority
              rw [priority_eq_2_domRank_of_green ps_i hgreen, hdom_eq]
            exact hne hprio
          · -- Red: k = 0 trivial; else h_kill_red or the A-∅ edge (k = 2|Q|+1,
            -- contradicting hD since domRank = k there).
            by_cases hkz : k = 0
            · have hprio_lb : 2 * (prune ps_i).domRank - 1 ≤ (prune ps_i).priority :=
                priority_ge_2_domRank_minus_1 ps_i hD
              omega
            · rcases red_or_A_empty_of_domRank_eq ps_i k hdom_eq
                  (by rw [← hdom_eq]; exact hgreen) with hk_red | hAempty
              · exact (h_kill_red hdom_eq hk_red).elim
              · -- A = ∅ edge: k = 2|Q|+1 contradicts hD (domRank = k there).
                obtain ⟨hgE, hrE, hk1⟩ := hAempty
                omega
        · -- domRank > k: priority ≥ 2*domRank - 1 ≥ 2*(k+1) - 1 = 2*k + 1 > 2*k
          have hdom_gt : k < (prune ps_i).domRank := by omega
          have hprio_lb : 2 * (prune ps_i).domRank - 1 ≤ (prune ps_i).priority :=
            priority_ge_2_domRank_minus_1 ps_i hD
          omega

  obtain ⟨i₀', hpre⟩ := hgreen_pre
  -- hgreen: priority 2k appears infinitely often — at a late HIT
  -- (domRank = k): A = ∅ would force the default dominating rank 2|Q|+1,
  -- but a hit at i ≥ 1 bounds k ≤ poolSize + arity ≤ 2|Q| — so A ≠ ∅,
  -- k = min A ∈ A; k ∈ red is impossible (h_kill_red); hence k ∈ green
  -- and priority = 2k (GOAL 1's first clause).
  -- k ≤ 2|Q|: at a red ≠ ∅ step i ≥ max(N₁, 1), the eventual domination
  -- gives k ≤ domRank_i, and a red rank is an active rank < poolSize + arity
  -- ≤ 2|Q| (the default-disjunct is excluded by red ≠ ∅).
  have hA_io := red_ne_empty_io nba w haccept ms0 hinit htrans
  have hk_le_card : k ≤ 2 * Fintype.card Q := by
    obtain ⟨i, hi_ge, hredne⟩ := hA_io (max N₁ 1)
    have hi1 : 1 ≤ i := by omega
    have hdom := hdom_ev i (by omega)
    have hle := domRank_le_poolSize_plus_arity_of_red_ne nba
      (macroStateSeq nba ms0 w htrans i).comp (w i) hredne
    have hpc := macroStateSeq_poolSize_le_card nba ms0 w htrans i hi1
    have har := Component.arity_le_card (macroStateSeq nba ms0 w htrans i).comp
    omega
  have hgreen : ∀ j, ∃ i ≥ j, priority i = 2 * k := by
    intro j
    obtain ⟨i, hi_ge, hdom_eq⟩ := hk_hits (max (max j i₀) i₀')
    refine ⟨i, Nat.le_trans (Nat.le_max_left j i₀)
      (Nat.le_trans (Nat.le_max_left (max j i₀) i₀') hi_ge), ?_⟩
    set psi := step nba (macroStateSeq nba ms0 w htrans i).comp (w i) with hpsi
    by_cases hgreen : (prune psi).domRank ∈ (prune psi).green
    · unfold priority
      rw [priority_eq_2_domRank_of_green psi hgreen, hdom_eq]
    · rcases red_or_A_empty_of_domRank_eq psi k hdom_eq
          (by rw [← hdom_eq]; exact hgreen) with hk_red | hAempty
      · exact absurd (h_kill_red_gen i (by omega) hdom_eq hk_red)
          (by intro h; exact h.elim)
      · -- A = ∅ edge: k = 2|Q|+1 contradicts k ≤ 2|Q|
        obtain ⟨hgE, hrE, hkD⟩ := hAempty
        omega
  have hgreen_io : ∃ i₀', ∀ i ≥ i₀', priority i ≠ 2 * k → priority i > 2 * k :=
    ⟨i₀', fun i hi => (hpre i hi).2⟩
  exact soundness_conclusion priority k hgreen_io hgreen

end LeanNbadet.Determinize.Soundness
