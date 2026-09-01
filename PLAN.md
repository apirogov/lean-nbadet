# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's PhD
thesis *"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020). Single-component Muller–Schupp soundness is
the current focus.

**Build:** `lake build LeanNbadet.Determinize.Correctness.Soundness` (green,
887 jobs, **0 errors, 5 sorries in 2 declarations**). Workflow rules in
`AGENTS.md` (mandatory build-after-every-edit, never `lake clean`, one lemma
at a time).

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
| R6 | **Cleanup**: delete `_broken` definitions/lemmas + OBSOLETE. All `_broken` defs and OBSOLETE lemmas removed (~1100 lines Pipeline + ~750 Soundness). 7 tree-model-needed lemmas restored: `mapIdx_preserves_s`, `prune_ranks_nodup`, `pruneWalk_ranks_nodup`, `reducedSucc_eq_leftChild_union_rightChild`, `green_iff_in_slice_and_ranksAtEmpty`, `step_pairwise_disjoint`, `accepting_successor_in_some_leftChild`. `accepting_run_visits_leftChild_inf` (flat, OBSOLETE) deleted. | ✅ |
| R7 | `step3_4_combined` for multi-element profiles. Uses `hstable` + `hmono` (hyps) + C1 + dense rank argument (`normalize_dense_rank_ge_of_frozen` + `rankProfile_kcutLast_ge_of_rank_ge`). Helper: `step3_4_r_ge_k_contradiction` (subst prune_eq, rfl for defeq, normalize_get_s bridge). | ✅ `8a32ea4` |
| R8 | **`hmono`** — cross-step profile monotonicity. **ALL <k machinery fully PROVEN.** **Pipeline.lean additions (all ✅)**: `flatMap_range_two_length`, `flatMap_range_two_getElem?_snd`/`_fst` (generic flatMap-of-pairs getElem? indexing), `step_getElem?_rightChild` (step[2m+1] = RC entry), `step_getElem?_leftChild` (step[2m] = LC entry), `prune_slice_set_injective` (slice position determined by set), `rc_survives_position_exact` (exact rank for <k survivors), `rc_pos_monotone` (order preservation). **Soundness.lean `hmono_step` restructure ✅**: shared machinery (hns_len, c_i1, hc_i1_arity, hdom_ps, h_parent_stays, ψ with else=`⟨0,arity_pos⟩`, h_ψ_rank, h_ψ_parent + all sub-helpers) hoisted BEFORE the left/right rcases; both branches share them. **Proven**: `h_ψ_p` (set uniqueness in disjoint slice — the old "w i/w ↑i" issue was variable shadowing), `h_ψ_rank` (dense ≤ orig), **`h_ψ_parent` (THE CRUX — full some/none case split: some via `parent_eq_some` + order/minimality via `rc_pos_monotone`/`parent_interval` + classify; none via `parent_none_no_smaller` + contradiction), left-child <k case (LC/RC slice ADJACENCY via `prune_slice_getElem_of_nonempty` filter-counts + `parent_eq_some` u_lc=u_rc + `profileLEk_append_ge` (LC rank ≥ k via green-argument + hfrozen) + chain + trans, right-child <k case (chain + h_ψ_p). | ⏳ (only ≥k seams remain in `hmono_step`) |
| R9 | `profileAt_stabilizes` (applies generic `profile_stabilizes` to `profileAt`). | ✅ `1a4c537` |
| R10 | `soundness` assembled: `profileAt_stabilizes` → `step3_4_combined` → `soundness_conclusion`. `hmono` discharged from `hmono_lemma` (hpool_ge_k + hfrozen + hdomrank_ge_k, `∀ i ≥ 1`). `hbounded` discharged by `profileAt_hbounded`. **Bridge partially proven:** `hgreen_io` domRank > k case ✅, green + domRank=k case ✅. **2 sorries remaining in bridge:** (1) k-never-red — red + domRank=k → stability contradiction (Step 4 det:1518–1532 argument), (2) hgreen — green i.o. (C1 + left-child argument). | ⏳ (2 sorries) |

**Verify strategy:** build after every `.lean` edit (per `AGENTS.md`), 0
errors before proceeding. All commits target 0 sorries.

---

### Current state (Aug 31 2026)

**Build:** green, 887 jobs, **0 errors, 5 sorries in 2 declarations**.

**Fully proven:**
- Pipeline.lean: 106 declarations, 0 sorries (+7 new: flatMap pairs indexing ×3,
  step LC/RC getElem?, `prune_slice_set_injective`, `rc_survives_position_exact`,
  `rc_pos_monotone`).
- Soundness.lean: `hmono_step`'s entire ANC <k machinery: `h_ψ_p`, `h_ψ_rank`,
  **`h_ψ_parent`** (the semantic crux — parent preservation with full
  some/none case split), left-child <k case (adjacency + append_ge + chain),
  right-child <k case (chain). All list/lex/kcut theory, stabilization,
  `step3_4_combined`, `hmono_lemma`, `hmono_step` structure.

**5 sorries in 2 declarations:**

| # | Declaration | Sorries | What remains |
|---|---|---|---|
| 1 | `hmono_step` | 3 | (a) left-child ≥k seam — same structure as <k case but with no LC/RC parent link when RC empty; (b) right-child ≥k seam root sub-case; (c) right-child ≥k seam parent sub-case. **Key insight (unproven)**: for rank p ≥ k, c_i1.comp.rank u ≥ k (u = RC(p) survivor: unchanged rank p ≥ k, or consolidated→green→≥domRank≥k), so `profileLEk k (rp c_i1 u) (rp c_i parent-chain)`. Blocked: u's parent chain in c_i1 for ≥k p isn't ψ-preserved (h_ψ_parent only covers <k); thesis (det:1479) just asserts "k_i-cut not influenced". |
| 2 | `soundness` bridge | 2 | (a) k-never-red (hgreen_io, det:1518–1532 Step 4): red + domRank=k → stability contradiction via "ranks > k get smaller after normalize" + run-state placement. (b) hgreen: green i.o. (C1 + left-child + hfrozen + stability, mirror of step3_4_combined Case A at i.o.). |

**Next work order (updated Aug 31 2026, post-Hpsi blocker analysis):**

All 5 remaining sorries were re-attacked; precise conclusions:
**FAITHFULNESS AUDIT (Aug 31 2026, vs thesis det:1468–1496):**
- Step case split: our `by_cases hp_rank : c_i.rank p < k` is equivalent to the
  thesis's `m_i ≥ k_i` split — for strictly-increasing profiles (proven:
  `rankProfile_strictly_increasing`) with last element = `c_i.rank p` (proven:
  `rankProfile_last`), `m_i ≥ k ⟺ c_i.rank p ≥ k`. ✓ FAITHFUL.
- Step-1 step case (i)/(ii) of det:1468–1477: our uniform `p ≤ pos_i` +
  `profile_monotone` at Step 5 covers both, via `profileLEk_trans`. ✓ FAITHFUL.
- The ≥k seam gap is a FORMALIZATION ARTIFACT (PLAN design decision 3): the
  thesis argues the cut comparison directly via the pipeline effect (red →
  gap closing; green → overwrite), but even that direct route needs the `<k`
  prefix correspondence between old and new cuts — no free lunch. The ANC
  framework is the right formalization; the seam is the correct discharge
  point. The single missing fact: `parent(u) = ψ(parent p)` for `rank p ≥ k`
  (which the fallback-ψ doesn't provide).

1. **≥k seams (3)** — blocked on the ANC-extension: for `rank p ≥ k` the local
   ψ's fallback (slot 0) doesn't identify `u`, so the k-cut comparison lacks
   the `<k`-ancestor correspondence. Both `profileLEk_append_ge` routes fail
   (the reverse `profileLEk k B (B ++ [r])` is FALSE when `B` is all-`<k` —
   extension is worse). Suggested attack: define a MIXED map ψ' = ψ on `<k`
   positions, u on p, show parent preservation for the `<k` ANCESTORS of p
   (they exist unless p is a ≥k root — separate easy case), run
   `cross_component_profileLEk_chain` with ψ'.
2. **k-never-red (1)** — priority i odd (`priority_even_iff_green`) and
   ≥ 2k-1 (`priority_ge_2_domRank_minus_1`); refute priority = 2k-1.
   Sub-case (a) "overwritten by smaller green" ALREADY impossible:
   domRank = k = min A means no green rank < k. Sub-case (b) "k marks an empty
   set": needs run-state-position tracking (all sets left of rank-k's slot
   empty → run state to the RIGHT → k not its ancestor → kcutLast > k) plus
   `normalize_dense_rank_strictly_lt_of_missing` (Pipeline.lean:851, PROVEN)
   → all ranks > k strictly decrease → kcut changes → contradicts hstable.
   ~300 lines.
3. **hgreen (1)** — i.o. LC visits: consolidated LC rank ≥ k (green argument);
   RC empty → green → domRank = k → priority 2k; RC non-empty → fresh rank
   ≥ poolSize > k → dense > k → kcut changes → contradicts hstable. ~300 lines.

1. **≥k seams (hmono_step)** — suggested attack: prove that for rank p ≥ k,
   u's k-cut equals the common <k ancestor chain's k-cut. Options:
   (i) extend ψ to map ≥k j to their ACTUAL surviving RC positions
   (needs rightChild nonempty — true in right-child case via h_right, but
   not uniformly), or (ii) direct kcut analysis using hfrozen +
   `normalize_dense_rank_ge_of_frozen` boundary tracking.
2. Close soundness k-never-red (hgreen_io red+domRank=k case): if k ∉ green
   with domRank=k, then k ∈ red (k ∉ slice ranks). Run state ρ(i+1) must be in
   a set right of rank-k's position; k not its ancestor → kcutLast > k; ranks
   > k strictly decrease through normalize → kcut changes → contradict `hstable`.
3. Close hgreen (green i.o.): mirror `step3_4_combined` Case A (green) at
   infinitely many left-child visits; combine with hstable for priority 2k.
4. Completeness proof (separate, heavy).

### Remaining-sorry analysis (Aug 24 2026, post-list-lemma session)

Both `hmono_step` RC sub-sorries share the goal `profileLEk k (rankProfile c_i1.comp u) (rankProfile c_i p)` where `u` is the right-child position in `c_{i+1}` (dense rank `≤ c_i.rank p` via `normalize_dense_rank_le`). The thesis argument (det:1468–1496) needs a **parent-chain correspondence** between `c_i` and `c_{i+1}`:

- **ANC <k case** (`c_i.rank p < k`): the entire parent chain of `p` has ranks `< k`. Under `hdom_i` (`domRank ≥ k`), `prune_preserves_low_rank_nonempty` keeps all these entries with their original ranks. `normalize` reranks them densely (≤ original, order-preserving via `normalize_rank_lt_iff`). The parent structure is preserved (parent = nearest `j > i` with `rank j < rank i`, and order is preserved). So `rp c_{i+1} u` has the same LENGTH as `rp c_i p`, pointwise `≤` → `profileLEk_of_pointwise_le`.
  - **✅ Framework PROVEN (`cross_component_profileLEk_chain` + `rc_survives_position`):** the parent-chain correspondence is now assembled from (1) `cross_component_profileLEk_chain` (turns "ranks ≤ + parents preserved along chain" into `profileLEk`, PROVEN), (2) `rc_survives_position` (gives `ψ j` = RC position in `c_{i+1}` for `<k`-rank `j`, PROVEN), (3) `h_parent_stays` (parents stay `<k`, PROVEN). **Key insight (verified Aug 24):** under `domRank ≥ k`, ALL positions with rank `< k` have nonempty right-children (no rank `< k` is red/green, via `nonempty_of_rank_lt_domRank`), so they survive prune with same ranks. Intervening entries (left-children with rank `≥ poolSize ≥ k`, or right-children of non-chain positions with rank `≥ chain entry's rank` by the nearest-parent property) do NOT become new parents. So the parent chain of `u` in `c_{i+1}` mirrors `c_i p`'s chain, with dense ranks `≤` original (via `normalize_dense_rank_le`). Combined: `profileLEk_of_pointwise_le` (same length, pointwise `≤`). **Remaining: prove `h_ψ_parent` (the parent-preservation step) + `h_ψ_p` (ψ p = u) + `h_ψ_rank` (rank ≤).**
  - **Key lemmas available (all PROVEN):** `nonempty_of_rank_lt_domRank` (Pipeline.lean: rank `< domRank` → entry nonempty, det:1479–1482), `prune_preserves_low_rank_nonempty` (nonempty + rank `< domRank` → survives with same rank), `normalize_dense_rank_le` (dense ≤ original), `normalize_rank_lt_iff` (order preserved), `normalize_dense_rank_ge_of_frozen` (orig `≥ k` + frozen → dense `≥ k`). The correspondence proof assembles these: (1) `<k`-rank RC entries nonempty + survive; (2) order preserved → parent relation preserved; (3) left-children dense `≥ k >` chain's `<k`; (4) intervening RCs have rank `≥` by nearest-parent.
  - **✅ PROVEN `cross_component_profileLEk_chain`** (Soundness.lean): the chain-restricted version of the correspondence lemma — takes a predicate `P` (the chain), `h_rank_le`/`h_parent` only for `P j`, and `h_parent_stays` (parents stay in `P`). This matches the thesis's actual scope (recursion only visits the chain). **This is the framework lemma** that the ANC <k case applies with `P j := c_i.rank j < k`.
  - **✅ PROVEN `rc_survives_position`** (Pipeline.lean): for position `j` with `c_i.rank j < k ≤ domRank`, the RC entry survives at a specific index in `(prune ps).slice` with rank `≤ c_i.rank j`. Returns the index + bounds. **This is the `ψ j` position map** for the ANC <k case.
  - **✅ PROVEN `step_length`** (Pipeline.lean): `step nba c x` has length `2 * c.arity`.
  - **✅ REFACTORED ANC <k case** (hmono_step, with `set_option maxHeartbeats 800000 in`): inline `ψ` via `Classical.choose` over `rc_survives_position`, applies `cross_component_profileLEk_chain`. **3 sub-sorries remaining**: `h_ψ_p` (ψ p = u, by uniqueness of RC set in disjoint pr.slice), `h_ψ_rank` (dense ≤ original, via `normalize_dense_rank_le` + `macroTransition_rank_eq_r`), `h_ψ_parent` (parent preservation — the crux: nearest-with-smaller-rank preserved through prune+normalize).
  - **⚠️ Perf caveat (maxHeartbeats band-aid):** `ψ`'s `Classical.choose` over `rc_survives_position` is expensive to elaborate (unfolds pipeline functions during dependent-Fin type-checking), blowing the default `200000` heartbeat budget. `set_option maxHeartbeats 800000 in` on `hmono_step` quadruples the budget so it compiles with the current `sorry`s. **Risk:** once `h_ψ_rank`/`h_ψ_parent` are non-`sorry` and also reference `ψ`, the budget may be exhausted again. **Fallback (NOT a correctness issue — only elaboration cost):** replace `ψ`'s `Classical.choose` with a concrete closed form `ψ j = ⟨(ps.take (2*(j:ℕ)+1)).filter (·.s.Nonempty) |>.length, _⟩` (pure list arithmetic, no pipeline unfolding) — this elaborates cheaply. The current `sorry`s are genuine open proof obligations, not errors hidden by the budget; a wrong proof would give a type error, not a timeout.
  - **✅ PROVEN `h_parent_stays`** (inline in hmono_step): if `c_i.rank j < k` and `c_i.parent j = some q` then `c_i.rank q < k` (via `parent_rank_lt`).
- **≥k seam case** (`c_i.rank p ≥ k`): the `<k` prefix of `rp c_i p` is preserved (via `prune_preserves_low_rank_nonempty` + `domRank ≥ k`), and the boundary rank (first `≥ k`) can only decrease (`normalize_dense_rank_le`). The kcut of `rp c_{i+1} u` is `≤` the kcut of `rp c_i p` → `profileLEk`. Use `rankProfile_kcutLast_ge_of_rank_ge` + `profileLEk_of_pointwise_le` on the `<k` prefix + boundary-decrease argument.
  - **Missing lemma:** `kcut_prefix_preserved_of_domRank_ge` — under `domRank ≥ k`, the `<k`-prefix of the rank-profile is preserved through prune (all `<k` entries survive with same rank).
- **Left-child case** (4129): if `ρ(i+1) ∈ leftChild(c_i, p, w_i)`, the left child gets fresh rank `poolSize + p ≥ k` (if right-child nonempty) or consolidated rank `≤ c_i.rank p` (if right-child empty, absorbing). The nonempty-right-child case: `profileLEk_append_ge` (fresh rank ≥ k) + right-child result for `R(p)`. The empty-right-child case: reduces to right-child with consolidated rank. Use `profileLEk_trans` + `leftChild_profileLEk`.

**`soundness` bridge:**
- **k-never-red** (4337): `domRank = k`, red → `k ∉ slice` (red_iff). Thesis (det:1518–1532): run-state is to the right of `k`'s position → `kcutLast > k` → removing `k` closes the gap → all ranks `> k` get strictly smaller dense rank → `kcutLast` decreases → contradicts `hstable` (kcut constant) or `h_step3_4` (kcutLast ≥ k).
  - **✅ PROVEN `normalize_dense_rank_strictly_lt_of_missing`** (Pipeline.lean) + `List.length_le_of_nodup_bounded_missing` (pigeonhole helper): if `k < r`, `k ∉ ps.map .r`, ranks distinct → dense rank of entry with original rank `r` is `< r` (gap closed). Available for use.
  - **Still needed:** the parent-chain correspondence (see below) to relate the run-state's kcutLast at `i+1` (dense ranks in `c_{i+1}`) to the boundary shift from `k`'s removal.
- **green-i.o.** (4382): C1 gives left-child visits i.o. At each, fresh rank `≥ k`; after normalize, dense rank `≥ k` (`normalize_dense_rank_ge_of_frozen` + `hfrozen`). If right-child empty → consolidated rank green → `domRank = k` → priority `2k`. If right-child nonempty → fresh rank in slice; by stability, kcut constant, so the fresh rank's effect must be `= k` (else kcut changes) → `domRank ≤ k` → `domRank = k` → green → priority `2k`. Either way priority `2k` i.o.
  - **Missing:** the Case-2 (right-child nonempty) sub-argument: fresh rank `> k` would extend the kcut (violating stability), so fresh rank `= k` after normalize, hence green → `domRank = k` → priority `2k`.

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

---

## 5. Thesis-to-Lean mapping (det:1454–1536)

The thesis soundness proof has 4 steps. Each maps to specific Lean lemmas.

| Thesis step | det:lines | Thesis argument | Lean lemma | Status |
|---|---|---|---|---|
| **1(a) normalize** | 1462–1466 | Preserves ordering, closes gaps → lex smaller, same length | `normalize_profile_le` (Gap 1) | ✅ PROVEN |
| **1(b) step** | 1468–1477 | Right branch: same rank. Left branch: child (longer). q_{i+1}∉Δ_t: better by rp_idx. | `hmono_step` case split (LC/RC); `profile_monotone` (q_{i+1}∉Δ_t); `cross_component_profileLEk_chain` (ANC <k framework); `h_ψ_rank` ✅ | ✅ structure + `profile_monotone` + RC scaffolding + ANC <k framework + h_ψ_rank; ⬜ 4 sorries (h_ψ_p, h_ψ_parent, ≥k seam, LC) |
| **1(c) prune <k unchanged** | 1479 | "no rank <k_i was red or green" → k-cut not influenced if m_i < k_i | `domRank ≥ k` hypothesis; `nonempty_of_rank_lt_domRank` (F1); `prune_preserves_low_rank_nonempty` | ✅ PROVEN (Pipeline.lean) |
| **1(d) prune ≥k boundary** | 1482–1496 | If m_i≥k_i: at least one rank removed; k_i red → shift down; k_i green → overwrote; neither shortens k-cut | `hmono_step` ≥k case; `prune_absorb_rank_le_of_later_empty` | ⬜ SORRIED (inside hmono_step) |
| **2 stabilization** | 1498–1506 | Finitely many profiles → ∃ i_0: p_i =_k p_{i+1} | `profileAt_stabilizes` (shifted to `i+1`) | ✅ PROVEN |
| **3 m_i ≥ k** | 1508–1512 | Contradiction: m_i<k → q_F → left child → green or k-cut longer | `step3_4_combined` | ✅ PROVEN |
| **4 k never red** | 1518–1532 | k red → run state to right → m_i>k → k removed → shift down → contradicts stability | `soundness` bridge | ⬜ SORRIED (1 of 2 bridge cases) |
| **Conclusion** | 1534–1536 | k active i.o. + never red → green i.o. → priority 2k → DPA accepts | `soundness_conclusion` | ✅ PROVEN (needs bridge) |

### Key design decisions

1. **`domRank ≥ k`** (not just `hfrozen` count): thesis det:1479 says "no rank <k_i was red or green" = `domRank ≥ k`. Added `hdomrank_ge_k` to `hmono_step`/`hmono_lemma`/`soundness`.

2. **`∀ i ≥ 1`**: `hdomrank_ge_k` only for `i ≥ 1`. `hmono_lemma` concludes `∀ i ≥ 1`. `profileAt_stabilizes` applied to shifted `fun i => profileAt (i+1)`.

3. **No ANC induction in thesis**: thesis argues about EFFECT of pipeline on k-cut, not about parent-chain correspondence. The ANC induction is a Lean formalization artifact. Under `domRank ≥ k`, the <k part is exactly preserved and the boundary can only decrease — this is the thesis's direct argument.

4. **`kcut_append_singleton` FALSE as stated**: `kcut k l = l` also holds when the only ≥k element is last (singleton `dropWhile`). Correct condition: `l.dropWhile (· < k) = []`.

5. **Pipeline lemmas (all PROVEN in Pipeline.lean)**: `step_ranks_nodup_gen`, `nonempty_of_rank_lt_domRank` (F1), `surviving_rank_below_domRank_from_nonempty` (F2), `prune_slice_map_s_eq_filter_nonempty` + order (W11), `prune_absorb_rank_le_of_later_empty` (red-elimination), `parent_eq_some` (Soundness.lean).

---

## 6. Inventory: OBSOLETE (flat-model, false or useless after R6 switch)

All OBSOLETE lemmas and `_broken` defs have been **DELETED** (R6 ✅).
Section retained for historical reference.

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
        │                              #   step_pairwise_disjoint / prune_slice_pairwise_disjoint (R3),
        │                              #   step_length / rc_survives_position / normalize_dense_rank_strictly_lt_of_missing (R8),
        │                              #   99 declarations, 0 sorries, ALL PROVEN
        ├── Examples.lean               # thesis running example (1 sorry: Set computability)
        └── Correctness/
            └── Soundness.lean          # lem:nba_to_dpa — R0–R10 in progress
                                       #   macroTransition/macroStateSeq (~2900),
                                       #   run_containment (~2987), profileAt (~3060),
                                       #   cross_component_profileLEk_chain (R8, ANC <k framework),
                                       #   84 declarations, 2 sorry-declarations (5 sorries)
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
5. **⚠️ Perf (maxHeartbeats band-aid on `hmono_step`):** the inline `ψ` via
   `Classical.choose` over `rc_survives_position` is expensive to elaborate
   (unfolds pipeline functions during dependent-Fin type-checking);
   `set_option maxHeartbeats 800000 in` quadruples the budget so it compiles
   with the current `sorry`s. **Risk:** once `h_ψ_rank`/`h_ψ_parent` are
   non-`sorry`, the budget may be exhausted again. **Fallback (elaboration
   cost only, NOT correctness):** replace `ψ`'s `Classical.choose` with
   concrete `ψ j = ⟨(ps.take (2*(j:ℕ)+1)).filter (·.s.Nonempty) |>.length, _⟩`
   (pure list arithmetic, no pipeline unfolding). A wrong proof gives a type
   error, not a timeout — the budget does not hide correctness issues.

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

*Living document. Update per session. The flat-model phase progress (Phases
1–4, the `[P2-*]` decomposition, "hmono tractable core DONE") has been
removed — it was built on the broken flat `normalize` and is obsolete. R6 deletion
complete ✅. R7–R10 in progress (see status table above). R8 ANC <k framework
(`cross_component_profileLEk_chain` + `rc_survives_position`) PROVEN; 3 sub-sorries
in ANC <k (`h_ψ_p`, `h_ψ_rank`, `h_ψ_parent`) + seam + left-child + 2 soundness
bridge remain. ⚠️ `maxHeartbeats` band-aid on `hmono_step` (perf, not correctness —
see Open risks #5).*
