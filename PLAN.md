# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's PhD
thesis *"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020). Single-component Muller–Schupp soundness is
the current focus.

**Build:** `lake build LeanNbadet.Determinize.Correctness.Soundness` (green,
887 jobs, 0 errors, 0 sorries in Soundness; 1 sorry in Examples blocked by
`Set = α → Prop` computability). Workflow rules in `AGENTS.md` (mandatory
build-after-every-edit, never `lake clean`, one lemma at a time).

---

## 1. The BLOCKER (diagnosed Aug 5 2026) — and the fix

**`hmono` (cross-step profile monotonicity) is FALSE in the original flat
model.** Concrete arity-1 counterexample: take a component with `ρ_i` at
position 0 and let `ρ_{i+1}` be an **accepting** direct successor
(`ρ_{i+1} ∈ leftChild(c_i, 0, w_i)`, right child non-empty). `step` yields
`[leftChild(0)@rank poolSize+0, rightChild(0)@rank 0]`; both survive `prune`;
the formalization's `normalize = mergeSort by rank · mapIdx rerank-to-id`
**sorts the tuple** → `ρ_{i+1}` lands at position 1. So
`position(ρ_{i+1}) = 1 > 0 = position(ρ_i)`, and on singleton profiles
`profileLEk k (profileAt (i+1)) (profileAt i)` (= `position_{i+1} ≤ position_i`)
is **false**.

**Root cause — model divergence from the thesis.** The thesis
(`det:434–443`, `det:1978–1993`) defines `normalize` to return `(α', t')` with
**`t' := tilde{t}`** (the post-prune tuple, **order unchanged**) and a
bijective `α'` respecting the rank preorder (ties broken arbitrarily). The
tuple order is NOT reordered, so the rank-tree parent
(`↑(i) := min_{i<j} {j | rank j < rank i}`, `det:496`) is **preserved** →
profiles are **multi-element** rank-tree paths → the accepting left-branch
makes a profile **longer** (= *better* in lex order `⪯`), which is how
Step-1 monotonicity `p_i ⪰_{k_i} p_{i+1}` holds. The formalization's
`mergeSort` flattens the rank tree (`parent = none` everywhere → singleton
profiles `[position]`), destroying the structure the thesis's monotonicity
REQUIRES.

**Literature check:** the flat model is NOT a known-correct variant. The
"any α' works" freedom in `det:438–439` is ONLY in tie-breaking `α'`, NOT in
reordering `t'`. It is not Schewe (Schewe orders by latest-appearance, not
rank). **Conclusion:** the flat model is a misreading; the fix is a
tree-preserving `normalize` that keeps tuple order and only reranks to a
compact order-respecting bijection.

**The fix (in progress):** replace `normalize` with
```
normalize ps := ps.mapIdx fun i e => ⟨e.s, (ps.filter (·.r < e.r)).length
                                      + ((ps.take i).filter (·.r = e.r)).length⟩
```
(dense rank with position tie-break; keeps tuple order; preserves the rank
tree). See §3 for the phased roadmap.

---

## 2. Key insight (discovered this refactor)

**The entire generic profile theory was ALREADY PROVEN and works for ANY
`Component` — including tree-model ones.** No re-proof needed. Specifically:
- `rankProfile_root` (parent = none → singleton profile)
- `rankProfile_cons_parent` (parent = some p → `rp j = rp p ++ [rank j]`)
- `walkUp_extra_left` (fuel stability via `Nat.strongRecOn`)
- `rankProfile_prefix_of_interval`, `rankProfile_extends`
- `rp_idx` (both directions, all 5 forward cases)
- `profile_monotone` (within-component: position `j ≤ i` → `profileLEk`)
- `profile_stabilizes` (takes `hmono` as a *hypothesis* — survives refactor)
- `profileLEk_of_profileLT`, `profileLT_rank`, `profileLT_prefix_diverge`

R4 therefore only needed the **parent characterization** for the
tree-model component (`preSliceToComponent_parent_def` etc., all `rfl`)
to connect the tree model to the existing generic theory. The "longer =
better" rule is already built into `profileLT`'s definition
(`a.take m = b.take m ∧ a.length > b.length` → `profileLT a b`).

**Naming convention:** the tree-model (correct) definitions have the clean
names (`normalize`, `preSliceToComponent`, `msComponentTransition`,
`macroTransition`, `macroStateSeq`, `run_containment`, `profileAt`). The
flat-model (broken) definitions have the `_broken` suffix
(`normalize_broken`, `preSliceToComponent_broken`, etc.). R6 deletes the
`_broken` stuff once `step3_4_combined` and `soundness` are reworked.

---

## 3. Roadmap R0–R10

| Phase | What | Status |
|---|---|---|
| R0 | OBSOLETE banners on 12 flat-model lemmas; doc cleanup | ✅ `883a949` |
| R1 | `normalize` core properties (preserves s/length/nonempty/union/pairwise; order-respecting; rank injective; rank < length) | ✅ `3f5671a`, `17df759` |
| R2 | `preSliceToComponent` (rank = `.r`, not `id`) + `_normalize` convenience + `_rank_eq`/`_sets_eq` accessors | ✅ `22db6db` |
| R3 | Extract `step_pairwise_disjoint`/`prune_slice_pairwise_disjoint` as model-independent; `msComponentTransition` (tree-preserving transition) | ✅ `faf9a69` |
| R4 | Tree-model parent characterization (`preSliceToComponent_parent_def`, `_eq_some_imp`, `_normalize_parent_def` — all `rfl`); `macroTransition_rank_eq_r` (rank = `.r`, definitional); `macroStateSeq`/`macroStateSeq_succ` | ✅ `3295a7d`–`2d5670b` |
| R5 | `run_containment` (4-step pipeline with `normalize_preserves_union`); `profileAt` (tree-model rank-profile of tracked run-state) | ✅ `4c02480`, `a723a1b` |
| Rename | Tree-model defs drop primes (clean names); flat-model defs get `_broken` suffix | ✅ `eab8096` |
| R6 | **Cleanup**: delete `_broken` definitions/lemmmas (blocked until `step3_4_combined` and `soundness` are reworked in R7/R10 — they reference `_broken` defs) | ⏳ (after R10) |
| R7 | `step3_4_combined` for multi-element profiles (replace `hsingleton` hypothesis with tree-model profile structure). Two cases: (a) `m_i < k` → accepting run visits left child → either green rank `p < k` (contradicts domRank minimality) OR extends k-cut (violates stabilization); (b) `m_i ≥ k`. Needs `hstable` + `hmono` + C1. | ⏳ |
| R8 | **`hmono`** — cross-step profile monotonicity. Three monotonicity components (det:1454–1496): (1) `normalize` makes profiles lex-smaller, (2) `step` makes profiles better, (3) `prune`/`merge` preserve k-cut when `m_i < k`. **Building blocks proven:** `profileLT_trans`, `profileLEk_trans`, `profileLEk_refl`, `profileEqk_refl`, `normalize_dense_rank_le` (dense rank ≤ original, pigeonhole), `normalize_rank_lt_iff` + `normalize_rank_le_iff` (order isomorphism), `profileLEk_of_pointwise_le` + `lex_of_pointwise_le` (pointwise ≤ → profileLEk).     **Remaining:** (a) parent preservation (`preSliceToComponent_normalize_parent_eq` — same parent chain before/after normalize; blocked on `Fin.cast` plumbing: the two components have `Fin c_orig.arity` vs `Fin c_norm.arity` types, and `Classical.choose` on equivalent-but-not-equal existentials; needs careful `Fin.cast` at every witness), (b) step monotonicity (three cases: right branch, left branch, non-direct successor), (c) prune k-cut preservation, (d) assemble `hmono`. | ⏳ |
| R9 | `hstable` from `hmono` + `profile_stabilizes` (generic, already proven, takes `hmono` as hyp) + `hbounded` (`profileRank_bound`). | ⏳ |
| R10 | Assemble `soundness` replacing the `True` stub: extract priority sequence from `msPriority` along `macroStateSeq`, apply `step3_4_combined` + `soundness_conclusion`; wire `ms0`/`hinit`/`htrans`/`hi₀_pos` from `initialComponent` + pipeline. | ⏳ |

**Verify strategy:** build after every `.lean` edit (per `AGENTS.md`), 0
errors + 0 sorries before each commit, one lemma at a time. R1–R5 + Rename
were additive (no breakage); R6 (delete `_broken`) is deferred until after
R7–R10 (the `_broken` defs are still referenced by `step3_4_combined` and
`soundness`); R7–R10 are the real proof work.

---

## 4. Inventory: what STAYS valid (model-independent)

Reuse these — they are about `step`/`prune`/`reducedSucc` or pure
list/order theory, with no dependency on the flat `normalize`:

- **Profile/order theory (all of these are generic over `Component`):**
  `profileLT`, `profileLEk`, `profileEqk`, `kcut`, `kcutLast`,
  `profileLT_singleton`, `profileLEk_singleton`, `kcut_singleton`,
  `kcutLast_singleton`, `profileLT_rank`, `profileRank_bound`,
  `profileLEk_of_profileLT`, `rp_idx`, `profile_monotone`
  (within-component), `profile_stabilizes` (takes `hmono` as hyp),
  `aux_anti_bounded_stabilizes`, `rankProfile_root`,
  `rankProfile_cons_parent`, `walkUp_extra_left`,
  `rankProfile_prefix_of_interval`, `rankProfile_extends`,
  `rankProfile_nonempty`, `rankProfile_last`,
  `rankProfile_elements_bound`, `rankProfile_suffix_bound`,
  `profileLT_prefix_diverge`, `soundness_conclusion`.
- **Pipeline (step/prune/reducedSucc):** `reducedSucc_disjoint`,
  `reducedSucc_union_eq_image`, `reducedSucc_eq_leftChild_union_rightChild`,
  `reducedSucc_pos_le_of_mem_image` (hmono core: leftmost reaching
  position `k ≤ p`; no `normalize` dependency),
  `rightChild_rank_eq_pos`, `leftChild_rank_eq_fresh`,
  `step_entries_normalized`, `nonempty_entry_survives_prune`,
  `nonempty_entry_survives_prune_rank_le` (B1), `prune_preserves_union`,
  `prune_keeps_nonempty`, `consolidated_rank_tracking`,
  `consolidated_lt_original_in_ranksAtEmpty`,
  `green_iff_in_slice_and_ranksAtEmpty`, `domRank_le_of_green`,
  `surviving_rank_below_domRank_from_nonempty`, `step_pairwise_disjoint`,
  `prune_slice_pairwise_disjoint` (extracted in R3).
- **Run tracking:** `acceptingRun_*`, `macroStateSeq_succ`,
  `accepting_run_visits_leftChild_inf` (C1), `run_containment` (flat;
  tree-model `run_containment` proven in R5).
- **Init:** `initialState`, `initialComponent` (single root, rank 0 — valid
  degenerate tree), `priority_even_iff_green`, `msPriority`.
- **DomRank:** `frequently_le_min_eventually_ge` (hdomrank_ge_k).
- **New tree-model lemmas (R1–R5):** `normalize_preserves_s`,
  `normalize_length`, `normalize_get_s`, `normalize_keeps_nonempty`,
  `normalize_preserves_union`, `normalize_preserves_pairwise_s`,
  `normalize_rank_injective`, `normalize_rank_lt_length`,
  `normalize_order_respecting`, `preSliceToComponent`,
  `preSliceToComponent_normalize`, `preSliceToComponent_rank_eq`,
  `preSliceToComponent_sets_eq`, `preSliceToComponent_parent_def`,
  `preSliceToComponent_parent_eq_some_imp`,
  `preSliceToComponent_normalize_parent_def`,
  `preSliceToComponent_normalize_Q_t_eq`, `msComponentTransition`,
  `macroTransition`, `macroStateSeq`, `macroStateSeq_succ`,
  `macroTransition_rank_eq_r`, `run_containment`, `profileAt`.

## 5. Inventory: OBSOLETE (flat-model, false or useless after R6 switch)

Marked `OBSOLETE` in source. Remove in R6 (not before — they're referenced
by `step3_4_combined` and `soundness`).

**False after switch (rank ≠ id, parent ≠ none, profiles ≠ singletons):**
- `preSliceToComponent_rank_eq_val`, `preSliceToComponent_parent_none`,
  `preSliceToComponent_rankProfile_singleton`
- `macroStateSeq_rank_eq_val`, `macroStateSeq_parent_none`,
  `profileAt_singleton`, `kcutLast_profileAt_eq_of_idxOf`,
  `profileAt_succ_eq_sortedIndex`

**True as list/step facts but USELESS for tree-model hmono** (which uses
"longer profile = better", not position bounds):
- `sorted_nodup_pos_le_rank`, `step_ranks_nodup`, `prune_ranks_nodup`,
  `sorted_prune_ranks_nodup`, `step_rank_below_count`,
  `rightChild_sorted_index_le`, `leftChild_sorted_index_le_of_empty_right`

**About the FLAT `normalize` (replaced by `normalize` analogs in R1):**
- `normalize_preserves_s_with_index`, `normalize_sorts_by_rank`,
  `normalize_keeps_nonempty`, `normalize_preserves_union`

**Takes `hsingleton` (now false) as a hypothesis** (restate for general
profiles in R7): `step3_4_combined`. Final assembly: `soundness` (the
`True` stub) — R10.

---

## 6. Design decisions (D0–D12)

| # | Decision | Status |
|---|---|---|
| D0 | cslib = pinned git dep `@ 87c249d`; project `lean-nbadet` | ✅ |
| D1 | Transition-based DPA primary (priority per transition, det:428) | ✅ |
| D2 | Fix `min-even` parity as a `def` with lemma linking to `2k/2k−1` | ✅ |
| D3 | No NBA completeness preprocessing (cslib NA is relation-based) | ✝ dropped |
| D4/D11 | Unified `MacroState` (Option B); basic = degenerate case | ✅ |
| D5 | Rank-tree shape as proof-field; **flat `normalize` does NOT preserve it** — tree-preserving `normalize` is the correct reading of det:434–443 | ✎ amended |
| D6 | Pairwise-distinct fresh ranks for `step` left children (proof variant, not literal `n+1`). **Open:** may need `parent_rank + 1` (det:1991, Safra-tree variant) if `normalize`'s order-respecting rerank of fresh ranks doesn't yield the thesis's rank-tree structure — investigate in R7/R8. | ✎ under review |
| D7 | `merge = identity` (Muller–Schupp canonical); choice-independence later | ✅ |
| D8 | Executable core (`step`/`prune`/`normalize` real `def`s for `#eval`) | ✅ |
| D9 | König's lemma from Mathlib (`konig_finite` ✅ proved, reusable) | ✅ |
| D10 | cslib read-only; missing notions defined in `LeanNbadet` | ✅ |
| D12 | Gentle pedagogy — Lean explained in Haskell terms | ✅ |

---

## 7. Lean lessons (operational cheat-sheet)

**Workflow:** edit `.lean` → `lake build ... 2>&1 | tee /tmp/build_check.log`
→ `grep -c "^error:" /tmp/build_check.log` → fix before writing anything
new. Builds take 2+ min; never re-run to inspect. Never `lake clean`
(deletes 600+ mathlib oleans, 30+ min rebuild).

**`Fin` pitfalls:**
- `simp [Fin.lt_def]` hits recursion — use `rw [Fin.lt_def]`.
- `Fin.cast h` bridges `Fin n` ↔ `Fin m` when `h : n = m`; `(i.cast h).val = i.val` by `rfl`.
- `⟨c.arity - 1, by omega⟩` FAILS (omega can't see `0 < c.arity` from structure field) — use `Nat.sub_lt c.arity_pos (by decide)`.
- `Fin.eq_of_val_eq` converts `(a:ℕ) = (b:ℕ)` to `a = b`.

**`omega` is linear-only:** no products/exponents. Use `Nat.add_mul`,
`Nat.mul_le_mul_right`, `Nat.pow_succ`. Can't handle `(a ++ suffix).length`
— `simp only [List.length_append]` first. Can't handle `min` in
`if-then-else` — `Nat.le_min.mpr ⟨h1, h2⟩`.

**`Option`/`Classical.choose`:**
- `Option.ne_none_iff_exists.mp hpar` gives `∃ r, some r = c.parent a` (backwards!) — use `.symm`.
- `by_cases h : c.parent i` FAILS — `by_cases h : c.parent i = none`.
- For `parent i = some j` extraction: `injection hpar with hj; subst hj; exact Classical.choose_spec h`.

**`Set` algebra:** `Set.mem_union` needs explicit args: `(Set.mem_union _ _ _).mp h`. `Set.mem_iUnion` rewrites all nested `iUnion`s at once (preferred over chained `rw`). `A ∪ B ∪ C` is LEFT-associative — `rcases h with ha | hb | hc` FAILS, use 2 `rcases`.

**Dependent-type `rw`:** `rw [equality] at goal` fails with "motive is not type correct" when the goal has `Fin n` terms and the rewrite changes `n`. Fix: `conv_lhs => arg N; rw [...]` or `Fin.cast`. `subst` only works on free variables, not expressions like `c.arity - 1`.

**`profileLT` gotcha:** `unfold profileLT` creates `let m := min ...` bindings that BLOCK `rw`. Use `change` to expand the `let` into the full expression first.

**`Nat.strongRecOn` pattern** (used in `walkUp_extra_left`, `rankProfile_prefix_of_interval`): state predicate as `∀ (d : ℕ) (k : Fin c.arity), measure(k) = d → goal(k)` — NOT just `goal(k)`. Makes IH useful for recursing on DIFFERENT positions.

**`List.Lex` dependent matching:** `rcases hlex with _ | hrel | hcons` FAILS when `hlex : Lex R (a₀ :: ...) (b₀ :: ...)` with `a₀ ≠ b₀` as separate free variables. Use helper `lex_cons_heads` that extracts `h₁ < h₂ ∨ h₁ = h₂` via `cases h with | rel hr => ... | cons hc => ...`, then case-split with `omega`.

**`List` API gaps in `Pipeline.lean` (use workarounds):** `List.Pairwise.append`, `List.Pairwise.disjoint`, `List.get_mapIdx`, `List.indexed`, `List.mem_cons_self`, `List.mem_nil`, `List.take_of_length_le` — NOT found. Use `simp`, `pairwise_iff_get`, manual induction.

**`take`/`if_pos`:** `List.take (n+1) (x :: l) = x :: take n l` by `rfl` (defeq). `if_pos hpx` needs `hpx : p x = true`, NOT `p x = false`. `dif_pos`/`dif_neg` for `dite`, NOT `if_pos`/`if_neg` (those are for `ite`).

**Computability:** `Set.Nonempty` not decidable for arbitrary `Set Q` even with `Fintype Q`. `attribute [local instance] Classical.propDecidable` makes `if` guards compile but forces `noncomputable def`. `native_decide` FAILS on `noncomputable` functions (e.g., `prune`).

---

## 8. Module layout

```
lean-nbadet/
├── lakefile.toml          # project + cslib git dep (pinned)
├── lean-toolchain         # leanprover/lean4:v4.31.0-rc2
├── LeanNbadet.lean        # library root
├── AGENTS.md              # build workflow rules (mandatory)
├── PLAN.md                # THIS FILE (single source of truth)
├── README.md              # thin entry point
└── LeanNbadet/
    ├── Basic.lean
    ├── Automata/Dpa.lean              # transition-based DPA + DBA→DPA bridge
    ├── Prelim/
    │   ├── ReducedSplitTree.lean      # reduced split-trees, shape invariants
    │   └── Konig.lean                 # König's lemma (proved, reusable)
    └── Determinize/
        ├── MacroState.lean            # Component (line 44), parent (87), idxOf (111)
        ├── Pipeline.lean              # step/prune/merge/normalize, normalize (647),
        │                              #   preSliceToComponent (~2690), msComponentTransition (~3226),
        │                              #   step_pairwise_disjoint / prune_slice_pairwise_disjoint (R3)
        ├── Examples.lean               # thesis running example (1 sorry: Set computability)
        └── Correctness/
            └── Soundness.lean          # lem:nba_to_dpa — R0–R5 done, R7–R10 remaining
                                       #   macroTransition/macroStateSeq (2132/2140),
                                       #   run_containment (2343), profileAt (2448)
```

---

## 9. Open risks

1. **D6 — left-child rank structure (investigate in R7/R8):** the
   formalization uses pairwise-distinct fresh `poolSize + p` ranks; the
   thesis MS variant uses `n+1` for ALL left children (`det:398–400`). Does
   `step` + `normalize` produce a rank tree matching the thesis's intended
   structure? If `normalize`'s order-respecting rerank of distinct fresh
   ranks gives a valid tree, fine. If not, may also need to fix `step`
   (left-child rank = `parent_rank + 1` per `det:1991`, Safra-tree variant).
2. **`parent` characterization:** `parent i = nearest j > i with rank j <
   rank i` (MacroState.lean:87). With real `.r` ranks, non-trivial — verify
   it matches the thesis's rank-tree parent (`det:496`). R4 confirmed the
   `rfl` characterization; the structure question is R7/R8.
3. **Risk #14 (relocate-rank-profile lemma, opt:299–302):** stated but not
   proved in thesis; linchpin of all Phase-7 optimizations. Required proof
   task for the optimizations phase (post-soundness).
4. **Completeness** (`L(DPA) ⊆ L(NBA)`, Phase 5): run-DAG, `good(i)`,
   König — heaviest remaining work after soundness; `l_i = 0` boundary
   (det:1838) and infinite run-DAG (det:1553) need finitary bridges.

---

## 10. Bug history (for reference)

- **`walkUp` fuel-guard bug (session 5):** guard was `if (p:ℕ) < (j:ℕ)`
  but `parent_right_of` gives `j < p`, so guard was always FALSE —
  `rankProfile` silently returned `[c.rank i]` for all `i`. Fixed to
  `if (j:ℕ) < (p:ℕ)`. No build error, just incorrect semantics.
- **`prune` direction bug (session 3):** `pruneGo` absorbed empty-set
  ranks into the next non-empty to the RIGHT, contradicting det:402–404
  ("onto the closest non-empty set to the LEFT"). Fixed by restructuring
  into `pruneWalk` (carries `held + trailing`).
- **Phantom proofs incident (session 7):** 8 "proven" lemmas from
  short-fast model were NEVER compiled. All had hallucinated "✅ PROVED"
  markers. Mitigation: mandatory build-after-every-edit rule (AGENTS.md).

---

*Living document. Update per session. The flat-model phase progress
(Phases 1–4, the `[P2-*]` decomposition, "hmono tractable core DONE") has
been removed — it was built on the broken flat `normalize` and is
obsolete. The R0–R5 refactor is the path forward.*
