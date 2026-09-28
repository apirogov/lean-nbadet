# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's PhD
thesis *"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).

**Current state (Sep 22 2026):** `lake build` green, **0 errors, 0 sorries**,
no axioms. The `soundness` theorem (`lem:nba_to_dpa`, det:1423–1537) is
fully proven (still under its eventual-k hypotheses). The σ per-transition
layer is COMPLETE (the four σ C-lemmas + `step_profile_monoσ` +
`hmono_stepσ`); route (b) — the level-passing lemma — has its equal-cuts
half landed (`kcut_eq_of_le_of_eq`, a8dd758) and its lex-case half drafted
(see the Sep 22 route-(b) notes below); the remaining crutch discharge is
the last mathematical piece before the unconditional `soundness'` wrapper. Since Sep 11: the D1 per-transition layer
(`step_profile_mono`/`hmono_step`/`hmono_lemma`) is now **room-free** (no
more `hpool`/`hfrozen` hypotheses there — the h_classify B3-disjunction
rework, the seam helper `ns_rank_ge_k_of_pruned_ge_poolSize`, and the
LC-seam visit-case split via `profileLEk_append_lt`); the eventual
k-hypotheses live only on the top-level `soundness` (D2/D3 ground). See
WP-M EXECUTION PLAN below for the merge-parametrization handoff. Workflow
rules in `AGENTS.md`.

## What's NOT done — next-step work packages

- **WP-D (hypotheses discharge + thesis-faithful reflow).** See the
  execution plan in the next section.
- **WP-M (merge-strategy parametrization, before WP-E).** See the granular
  execution plan **§ WP-M EXECUTION PLAN** below (thesis-faithful merge
  properties, MergeSpec contract, stepwise milestone chips M0–M5, guardrails).
- **WP-E (completeness).** `lem:dpa_to_nba` (det:1916): DPA accepts ⟹ NBA
  accepts, via the run-DAG, `good(i)` sets, and König's lemma. New
  substantial proof effort; the König side is available in `Prelim/Konig`.
- **WP-C (automaton-level packaging).** Construct `determinize : NBA → DPA`
  as an automaton (finite macro-state space: arity ≤ |Q|, ranks bounded) and
  state the iff `w ∈ L(NBA) ↔ w ∈ L(DPA NBA)` using WP-D + WP-E.
- ~~WP-B (general merge)~~ — superseded by WP-M above.

---


---

# WP-M EXECUTION PLAN — merge-strategy parametrization (granular handoff)

**Status baseline (what a simpler agent starts from; Sep 12 2026):**
`lake build` is GREEN, 0 errors, 0 sorries, 0 axioms. `soundness` (det:1423)
is fully proven. The per-transition monotonicity layer (D1:
`step_profile_mono`/`hmono_step`/`hmono_lemma`) is ROOM-FREE — its only
step-hypothesis left is `k ≤ domRank` per step. The eventual k-hypotheses
`hpool_ge_k`/`hfrozen`/`hdomrank_ge_k`/`hk_hits`/`hk_pos` remain ONLY on the
top-level `soundness` signature (they feed the step-3 engine
`step3_4_combined`; discharging them is WP-D D2/D3, a separate task).

## M.0 Thesis merge rules — get these EXACTLY right (from determinization.tex)

The pipeline order is `step → prune → merge → normalize` (det:1097–1102).
- The pruned pre-slice $(\tilde\alpha,\tilde t)$ carries its dominating rank
  $k$ (= min of active ranks of THIS transition, computed by prune).
- `merge` returns a pre-slice $(\check\alpha,\check t)$ via a grouping of
  the tuple indices into NON-OVERLAPPING ADJACENT INTERVALS
  $I_1,\ldots,I_{n'}$ where $\min I_1 = 1$, $\max I_{n'} = \tilde n$, and
  $\min I_j = \max I_{j-1} + 1$ (intervals are ordered and contiguous —
  det:1139–1142).
- **Constraints on the grouping (det:1145–1150):** for all $j$ and all
  $l \in I_j$:
  - (C1) if $\tilde\alpha(l) < k$ then $|I_j| = 1$ — sets with rank < k are
    NOT merged at all.
  - (C2) if $\tilde\alpha(l) = k$ then $\max I_j = l$ — the set with rank k
    is not merged with any set to the RIGHT of it (it may still absorb sets
    to its left, i.e. be the LAST member of its interval).
- **Result (det:1151–1155):** $\check S_i := \bigcup_{j \in I_i} \tilde S_j$
  and $\check\alpha(i) := \min\{\tilde\alpha(j) \mid j \in I_j\}$ — the union
  of sets and the MINIMUM of ranks within each interval.
- After merge, `normalize` is applied as before (det:1250–1254).
- The three strategies (det:1257–1281):
  1. **Identity / Muller–Schupp**: every index its own interval (finest
     partition; the current code).
  2. **Maximal collapse**: the coarsest partition satisfying the constraints.
  3. **Safra emulation**: intervals that are not singletons span exactly the
     complete subtree rooted in a GREEN rank; formally the unique smallest
     intervals such that for all $i, l \in I_i$:
     $\tilde\alpha(l) \in G \Longrightarrow \lsibling(l)+1 \in I_i$
     (det:1273–1281); the subtree of $\ell$ spans indices
     $\lsibling(\ell)+1,\ldots,\ell$ (det:513–515).
- **Nondeterminism in general (det:1107, 1129–1133, 2403).**  Merge is a
  LOCAL choice, not a fixed function: the grouping is "not uniquely determined
  in general" — only the C1/C2 pair constrains it.  The successor "can [be
  chosen] dynamically, depending on the input or already computed information"
  (det:2403) — e.g. the check-if-state-already-constructed policy.  The
  three listed strategies (identity, maximal collapse, Safra emulation) are
  DETERMINISTIC LOCAL-DATA instances.  The current `MergeStrategy` model
  (`choose : (ps, k, G) → MergeSpec ps k`) misses both axes.  The
  general model: (a) `MergeStrategyRel` = admissibility predicate
  `(ps, k, G, spec) → Prop`; (b) inhabitedness = the identity grouping is
  always admissible (C1/C2 trivial for singletons), so the relation is total;
  (c) `macroStateSeqσRel` = inductive relation where `ms(n+1)` is a
  transition via ANY admitted spec, with `run_containmentσ_rel`/
  `hmono_lemma_rel` ∀-quantified over admissible sequences; (d) the
  history-dependent policy = prefix-dependent admission (the relation carries
  the constructed-so-far space).  The per-transition layer (the σ C-suite,
  `step_profile_monoσ`, `hmono_stepσ`) SURVIVES UNCHANGED — it is
  hypothesis-driven and never asks where the spec came from; determinism is
  baked in only at `macroStateSeqσ` (functional def) and the two preambles'
  `σs.choose` sites.  (A second benign axis, det:2376: the rank-assignment
  permutation when closing gaps — "structurally the same tree in any
  case"; the current code fixes `normalize`'s mapIdx rerank.)
- Correctness-relevant invariants the proofs actually rely on:
  - (det:1481–1483) merge may NOT modify sets with ranks < $k_i$.
  - (det:1493–1496) prune/merge cannot make the $k_i$-cut shorter: for prune
    that would imply a rank < $k_i$ was green; for merge, that it collapses
    ranks < $k_i$ (forbidden by C1).
  - (WP-E later) det:1864–1870: the rank-k set is never merged rightward
    (C2) nor into its left subtree boundary (that has rank < k ⟹ C1).

## M.0.a Merge consequence table (what each downstream proof consumes)

| Property | Needed where | Supplied by |
|---|---|---|
| entries' sets stay pairwise disjoint | seam oblig. (hdj) | unions of disjoint sets |
| entries stay nonempty | seam oblig. (hne) | unions of nonempty sets |
| `< k` entries: singleton, same set, same rank | B3 disjunction direction 1; ψ-family; `macroStateSeq_rank_density` (hsurj); the `poolSize ≤ value` fresh-classification arguments | C1 |
| position map `slot : Fin pr.len → Fin mg.len`, `< k` positions shifted by group compaction | slot bridges (WP-M3) | ordering of intervals |
| `rank k` slot unchanged, rightmost member of its group | seam helper's ≥k count-up | C2 + min-rank rule |
| min-of-group rank rule | pruned-value classification (`step_entry_shape` analogue) | definition |

## BUILD HYGIENE (Sep 16 — commit 32940e1)
- **The whole project builds with 0 warnings, 0 errors, 0 sorries.**  All 222
  warnings were mechanical and were fixed, none ignored: 144 unused simp
  arguments removed, 32 unused binders renamed `_`-prefixed (signatures
  preserved; no named-arg callers existed), 25 `push_neg` → `push Not`,
  4 `List.take_succ` → `List.take_add_one` (with `List.take_succ_cons` — a
  distinct non-deprecated lemma — restored after the blanket rename),
  `Set.inter_union_diff` → `Set.inter_union_sdiff`, 6
  `convert … <;> rfl` → the sequential `; rfl` form, 2 genuinely dead rfl
  suffixes and 2 dead `first`-branches deleted, 1 `simpa using h1` →
  `simp at h1`.
- **Linter lessons**: the `<;>` lint asks for the SEQUENTIAL `;` form, not
  deletion — deleting the `rfl` broke 8 proofs where it does work (caught by
  the build; only the two `rfl` the "never executed" linter flagged were
  genuinely dead).  A blanket lemma-name rename must not catch longer names
  with the deprecated one as a prefix (`take_succ` vs `take_succ_cons`).

## M-STATUS (Sep 16 — M5.2 + M4.1–M4.4b ALL LANDED incl. hpsiσ_parent; commits 64e85f7 / 4797f86 / 8aca825 / 1006ad8 / a5a3fbe / 5b3a033 / 04f14b9 / 8aca825-line / f8e1052)

### M4.4c DECOMPOSITION PLAN — `step_profile_mono` (design freeze; no code
changes until this plan is reviewed)

**The problem.** `step_profile_mono` (Soundness.lean:1976–3977, ≈2000 lines,
one proof) mixes four logical layers and contains ≈250 lines of duplicated
machinery. The σ-rework must not re-clone this monolith. The plan below
decomposes it into standalone lemmas — each proved ONCE, used by BOTH the
identity version (ψ = `hpsi`-family) and the σ version (ψ = `hψσ`-family).

**Current block map** (line ranges are pre-refactor):

| # | Block | Lines | Content |
|---|-------|-------|---------|
| P1 | preamble | 1992–2029 (38) | locals, density, rank bridge |
| P2 | ψ-def + facts | 2030–2124 (95) | hψ_val/pr_lt/s/r_exact/pos_lt — ALL duplicated by the standalone `hpsi`-family (Hpsi.lean) |
| P3 | h_classify + rank-def + norm-iff | 2125–2173 (49) | B3 disjunction (standalone already: `pruned_lt_domRank_origin`), bridge one-offs |
| P4 | h_ψ_parent | 2174–2291 (118) | ALREADY standalone: `hpsi_parent` / `hpsiσ_parent` |
| P5 | h_gek (the ≥k seam) | 2293–3372 (1080) | see B-subtree |
| P6 | left-child case | 3373–3838 (466) | see C-subtree |
| P7 | right-child case | 3839–3977 (139) | see C-subtree |

**The B-subtree (the seam, 1080 lines):**
- B0 opening + rank-u bound (2310–2349, 40 lines)
- B1 root case (2350–2413, 64 lines)
- B2 Case A, parent q with rank q < k (2414–2594, 181 lines):
  boundary-step machinery (αβγδ, 40) → window bound (ε, 50) → minimality (ζ, 31)
  → boundary-parent fact + chain assembly (θ, 45+15)
- B3 Case B, parent q with rank q ≥ k (2595–3372, 778 lines): chain_descent_lt_split into
  - regime (i), first <k node t₀ on the chain (2600–3105, 506 lines):
    survivor machinery at t₀ (41) → the (δ) exclusion that no z' ∈ (p,t₀) has
    rank < k (206!) → the (ε) final assembly (257): generic helpers h_elems_le /
    hcount_mono / hψ_sigma (56), hpin the witness-slot extractor (33), the (ζ)
    c₁-side floor exclusion (61, strategy-specific), (η)/(θ) chain splits (50),
    the boundary crux via RC(child) witness or absorber (40), final (λ) (10)
  - regime (ii), the chain all ≥ k (3106–3372, 267 lines): two
    rankProfile_head_le decompositions → the head comparison h₁ ≤ r₀ via
    hpin/absorber (75, duplicating the absorber idiom a THIRD time) →
    singleton-kcut comparison (40)

**The C-subtree (the LC/RC cases, 605 lines):**
- C0 shared survivor-position setup (3415–3425, 3840–3872; ~40 lines duplicated 2×)
- C1 RC-case rank p < k: ψ p = u by set-uniqueness (57 lines; the disjointness
  idiom duplicated at 3434–3449!) + one chain call
- C2 RC-case rank p ≥ k: floor + h_gek call at u (36 lines)
- C3 LC-case rank p < k: adjacency u_rc = u_lc+1 (50, duplicated at 3633–3672),
  pr-rc-r exactness via set-uniqueness (20, THIRD dup), the fresh/consolidated
  rank split (40, the green-floor idiom duplicated at 3762–3800), parent_eq_some
  with the trivial minimality + append machinery (30)
- C4 LC-case rank p ≥ k: RC(p) nonempty: within-component monotone + h_gek at
  u_rc (150); RC(p) empty: absorber idiom (FOURTH dup, 70) + h_gek at u_lc (20)
- The idxOf/profileAt plumbing: 4 copies (~20 lines each) of the same
  `idxOf_unique`-based `rankProfileOf = rankProfile` derivation.

### Design

**Reuse, don't redo (existing standalone infra — all verified present):**
`cross_component_profileLEk_chain` (RankTree:1692, takes c_orig c_norm ψ P
h_rank_le h_parent h_parent_stays — FULLY generic); `chain_descent_lt_split`;
the `parent_*` family; the `rankProfile_*` family; the `kcut` family;
`pruned_lt_domRank_origin` (B3, generic); the Pipeline shape lemmas;
`prune_slice_rank_ge_between_slots`; `prune_slice_slot_eq_filter_count` /
`filter_nonempty_position_lt`; `prune_slice_getElem_of_nonempty` /
`prune_slice_set_injective`; `nonempty_entry_survives_prune_rank_le` /
`prune_absorb_empty_rank_le`; `consolidated_lt_original_in_ranksAtEmpty` /
`green_iff_in_slice_and_ranksAtEmpty` / `domRank_le_of_green`;
`ranks_injective_of_map_nodup`; the `hψ`-family (Hpsi 968+) and
`hψσ`-family (Hpsi 211–838) — IDENTICAL fact-shapes on both sides;
`pruned_ranks_dense_of_lt_k` (the h_val supplier for the σ side);
the `mergeSlice`/`mergedEntry`/`normalize_mergeSlice_rank_lt_iff` family;
`macroStateSeqσ` + `run_containmentσ` + `profileAtσ`.

**The seam-context bundle** — the single source of strategy-dependence.
The B/C-blocks only ever consume eleven things from the outer scope:
the rank bridge (`c₁.rank i' = the dense-normalized rank at i'`),
the ψ-package (val/pr_lt/s/r_exact/pos_lt/rank_le/parent), the classify
(B3 — *defaultable* via `pruned_lt_domRank_origin`), the arity identity
(hc₁_arity), and the ≥k seam floor. Package them as ONE structure:

```lean
structure StepCtx (nba : NA.Buchi Q Symbol) [Fintype Q] (k : ℕ) where
  poolSize poolSize₁ : ℕ
  c  : Component Q poolSize
  c₁ : Component Q poolSize₁
  x  : Symbol
  hpos : 0 < (normalize (prune (step nba c x)).slice).length
  hdom : k ≤ (prune (step nba c x)).domRank
  hpr_nodup : ((prune (step nba c x)).slice.map (·.r)).Nodup
  h_arity : c₁.arity = (normalize (prune (step nba c x)).slice).length   -- c₁-side form varies
  hrank : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) = ...                    -- the rank bridge
  ψ      : Fin c.arity → Fin c₁.arity
  hψ_rank / hψ_parent / hψ_pos_lt / hψ_r_exact / hψ_pr_lt                -- the <k package
  hfloor : ∀ (e₀ : PreEntry Q), e₀ ∈ step nba c x → e₀.s.Nonempty → k ≤ e₀.r →
      ∀ u, u < (prune (step nba c x)).slice.length →
      ((prune (step nba c x)).slice[u]'…).s = e₀.s →
      k ≤ (c₁.rank ⟨u, …⟩ : ℕ)                                            -- the ≥k seam floor
```

**KEY DESIGN QUESTION for the σ side — h_arity.** In the identity case
`c₁.arity = (normalize (prune …).slice).length`; in the σ case
`c₁.arity = (normalize (mergeSlice (prune …).slice spec)).length`. All
B/C blocks must therefore be written in terms of `c₁`-rank/`c₁`-parent and
the bridge fields ONLY, never in terms of pruned positions directly.
Wherever the identity proof compares *pruned positions* (the σ-count forms
`u.val = #(filter nonempty (take J))`, the adjacency `u_rc = u_lc + 1`, the
window minimalities over pruned slots), the σ version translates via the
slot map per the pattern in G8 below — those few sites are isolated in
per-side glue lemmas (see S-side deltas), and the shared blocks take the
translated facts as hypotheses. Where a fact is stated as a *pruned-position*
quantification INSIDE a block, it becomes a hypothesis of that block.

BUT if this per-site translation approach still leaves too much glue in the
B/C bodies, the fallback (45-minute evaluate-then-decide step, phase γ
entry) is: state the B/C blocks ONCE against an ABSTRACT second component
`c₁` with a generic "position map" interface (an order-embedding
`slotty : ℕ → ℕ` with monotone + image-of-window properties), where the
identity side instantiates `slotty = id` and the σ side `slotty = grp`.

**New lemma inventory** (names final at implementation time; `est.` = target lines ≤ 200):

*Generic (Pipeline/RankTree/ProfileTheory placement; no strategy content):*

| name | content | est. | dedupes / source |
|---|---|---|---|
| G1 `stepWindow_rank_ge` | parent window: entries at (2p+1, 2q+1) have rank ≥ rank p | 55 | from B2-ε |
| G2 `survivor_slots_adjacent` | LC(p), RC(p) both nonempty ⟹ pruned positions differ by 1 | 50 | 2 sites (C3, C4) |
| G3 `absorber_last_nonempty_rank_le` | the Nat.find absorber idiom packaged | 70 | 4 sites (B3i-crux, B3ii-heads, C4) |
| G4 `consolidated_green_floor` | consolidated ⟹ green ⟹ ≥ domRank | 40 | 3 sites (C3, C4, B2-fresh) |
| G5 `unique_shared_set_slot` | pairwise-disjoint pruned slice ⟹ set-eq ⟹ position-eq | 35 | 3+ sites (C1, C3) |
| G6 `survivor_slot_of_mem` | the C0 packaging (survivor entry → position + set + rank-le + c₁-lift) | 40 | 2 sites (LC, RC openings) |
| G7 `rankProfileOf_eq_of_mem` | the idxOf plumbing | 20 | 4 sites |

*σ-side seams (new):*

| name | content | est. |
|---|---|---|
| S1 `merged_normalize_rank_ge_k` | the σ seam floor: merged value ≥ k + distinctness + k distinct quiet pruned values ⟹ dense rank ≥ k | 80 |
| S3 `macroStateSeqσ_rank_density` | mirror of `macroStateSeq_rank_density` via `normalize_rank_surjective` + `macroTransition_rank_eq_r` | 40 |
| M1 `grp_slot_of_window_member` | a slot with a member in a position window has its merged value ≥ the window's rank bound (the σ side of B2-ζ-style minimalities) | 40 |

*The seam blocks (shared proofs, written ONCE against the bundle):*

| name | content | est. |
|---|---|---|
| B1 `gek_seam_root` | the root-seam singleton-kcut compare | 70 |
| B2 `gek_seam_parent_lt_k` | the boundary-parent case (uses G1/G5 + the chain) | 140 |
| B3a `gek_no_lt_k_in_gap` | the (δ) exclusion: no z' ∈ (p,t₀) with rank < k | 150 |
| B3b `gek_regime_gap` | regime (i) assembly (uses G3 + floor + B3a) | 170 |
| B3c `gek_regime_all_ge` | regime (ii) (uses G3 for the head compare) | 120 |
| B4 `gek_seam_profileLEk` | the master: parent-none/some + q-k split; the former h_gek ∀-statement verbatim | 40 |

*The C blocks (also against the bundle):*

| name | content | est. |
|---|---|---|
| C1 `right_child_lt_k_step` | ψ p = u + one chain call | 60 |
| C2 `right_child_ge_k_step` | floor + B4 | 50 |
| C3 `left_child_lt_k_step` | adjacency + freshness split + parent assembly | 120 |
| C4 `left_child_ge_k_step` | within-component monotone or absorber + B4 | 100 |

*The compositions:*

| name | content | est. |
|---|---|---|
| D1 `step_profile_mono` (identity, refactored) | preamble (~40: build the bundle from the existing hψ-family + floors) + thin LC/RC dispatch | ~200 |
| D2 `step_profile_monoσ` | the σ preamble (ψσ-family + h_val via `pruned_ranks_dense_of_lt_k` + S1 floor) + the same dispatch | ~200 |
| D3 `hmono_stepσ` | thin wrapper mirroring `hmono_step` (the M4.4 endgame target: the σ-general soundness consumes this shape) | 60 |

**File-level organization (the 6k-line monoliths end here).**  Current sizes:
`Pipeline.lean` 7233 lines, `Soundness.lean` 6066, `ProfileTheory.lean` 2655,
`RankTree.lean` 2052, `Hpsi.lean` 1557.  The decomposition lands in dedicated
modules; no block lands in Soundness.lean unless it IS the eventual
soundness assembly:

| module | content | receives |
|---|---|---|
| `Pipeline.lean` | step/prune/normalize/merge machinery (stays; the G-helpers G3a/G4/G5/G6 live here, at the families they extend) | nothing new |
| `Correctness/StepCtx.lean` (NEW) | the per-transition correspondence bundle + the B/C seam & child blocks | StepCtx, B1–B4, C1–C4 (they consume Pipeline+RankTree+Hpsi+ProfileTheory only) |
| `Correctness/Hpsi.lean` | the ψ/hψσ families + G1 (window bound; needs Pipeline+RankTree) | the σ seams S1's *spec-level* part lives in Pipeline (mergedEntry floor), the sequence-level S3 in StepCtx |
| `Correctness/Soundness.lean` | shrinks: keeps the run/sequence layer (macroStateSeq families, run_containment, profileAtσ), the boundaries (stabilization, step3_4 engine), and the two thin compositions D1/D2 + D3 | loses P2/P4 in the shrink-phase, loses B/C in the B-phase; k-by-k the ≈2k-step body dissolves into StepCtx blocks |
| `Correctness/RankTree.lean` | pure tree/profile: G7 lands here (done) | nothing new |

The B-phase's B-blocks and the δ-phase's `step_profile_monoσ`/`hmono_stepσ`
all live in `StepCtx.lean`.  Estimated end state: `Soundness.lean` ≈ 3.9k
lines (the 2k step body moves out), `StepCtx.lean` ≈ 1.6k, and no file gains
more than one logical layer.

**B-phase LANDED (62be5a9):** the boundary-parent case (B2, the verbatim
(α)-(θ) machinery: step-index bounds, the RC(q) survivor slot, the position
order, the window bound, the slot minimality, the boundary-parent fact, the
chain assembly) extracted as the toplevel
`profileLEk_boundary_of_parent_lt_k` in `Correctness/StepCtx.lean`. The lemma
is FULLY HYPOTHESIS-BASED (the survivor packaging, the classify-default, the
σ-count facts, the window bounds arrive as hypotheses), so the σ side can
instantiate it with slot-map-translated facts. B1 (the root case) landed as
`profileLEk_root_of_rank_le`. Soundness: −250 net lines so far in the B-phase.

**δ-phase seams LANDED (4f0bc6f, e8b6843, 8c087ae):** the σ-side floors and
bridges are in place — S3 `macroStateSeqσ_rank_density` (the σ rank names are
dense; normalize's surjectivity is unconditional), the σ quiet-supplier
`macroStateSeqσ_quiet_of_rank_ge` (supplied from the σ-component's own
density), S1 `merged_normalize_rank_ge_k` (the σ seam floor at the mergedEntry
level: quiet values + merged value ≥ k ⟹ dense rank ≥ k, via C1-singletons
and the duplicate-tolerant `normalize_rank_ge_count`), M1
`mergedEntry_ge_of_members_ge` (merged value ≥ B when every member is ≥ B)
and `normalize_dense_le_of_le` (the dense-order mirror for the σ-side
ζ-minimalities).  Supporting: `filter_below_length_ge_of_quiet`,
`normalize_rank_ge_count`, `filter_length_le_of_imp`, `filter_or_length`,
`normalize_rank_surjective_of_eq`; `normalize_rank_surjective` generalized
(no injectivity needed).  NEXT: `step_profile_monoσ` (assemble the StepCtx
blocks with the σ facts) + `hmono_stepσ`.

**C-phase COMPLETE (2e9e2a1):** the LC/RC cases are now six toplevel
hypothesis-based lemmas in `Correctness/StepCtx.lean` —
`psi_eq_survivor_slot` (set uniqueness, 2 sites), `right_child_lt_k_step`,
`right_child_ge_k_step`, `left_child_lt_k_step` (adjacency + parent assembly +
ANC chain), `left_child_ge_k_step` (monotonicity-or-absorber + the seam) —
plus two shared generalizations: `survivor_floor_dense` (the ≥k survivor floor
lifted to the dense rank; 3 sites, the LC-absorber's consolidated-green-floor
dance subsumed) and `survivor_slot_sets` (the sets-identification bridge as a
hypothesis; rfl for the macroTransitionMS components).  The run-state witness
arrives as an abstract `q` with `q ∈ c₁.sets u` — the ρ-coupling stays
caller-side.  Soundness: 4650 → 4379 in the C-phase.

**B-phase COMPLETE (a285869):** the whole ≥k seam (the former 1080-line
B-subtree of `step_profile_mono`) is now five toplevel hypothesis-based lemmas
in `Correctness/StepCtx.lean` — B1 `profileLEk_root_of_rank_le`,
B2 `profileLEk_boundary_of_parent_lt_k`, B3a `gek_no_lt_k_in_gap`,
B3b `gek_regime_gap`, B3c `gek_regime_all_ge`, composed by the master B4
`gek_seam_profileLEk` (the former `h_gek` ∀-statement).  Two shared
generalizations landed along the way: `psi_sigma_of_lt_k` (the ψ-position
fact, 5 sites) and `survivor_slot_witness` (the `hpin` witness-slot extractor,
2 defs + 4 call sites).  `step_profile_mono`'s seam is now a 13-line adapter.
Soundness: 6066 → 4650 in the B-phase+dedup rounds.  Next: the C-subtree
(LC/RC cases, ~600 lines) with the same pattern, then the δ-phase (σ rework).

**THE SLOT-MAP REFACTOR (the δ-phase execution design; thesis-aligned,
no duplication).**  The B/C blocks' statements speak the identity pipeline's
counting language: "the surviving entry's position = #live entries before it"
(`u.val = count(2p+1)`, `ψ j = count(2j+1)`).  Under σ the survivor's slot is
`grp(count)` (hψσ_val), not the count — so the statements, not the proofs,
need the abstraction.  Everything the proofs actually consume about the map
from pruned positions to component slots is:

1. monotonicity: `a ≤ b ⟹ ω a ≤ ω b`  (identity: x ↦ x; σ: `MergeSpec.mono`);
2. no-skip: `ω b < ω c` whenever `b < c` and the entry at `b` has rank `< k`
   (identity: trivial; σ: the `< k` entry sits in its C1 singleton group, so
   no later group can absorb its slot).

The refactor states the eight count-form StepCtx lemmas once more with the
count replaced by an abstract `ω : ℕ → ℕ` satisfying 1+2 (hypothesis-form:
`hω_mono`, `hω_noskip`, plus `ψ`-image compatibility `hψ_img : (ψ j).val =
ω (survivor j)`), proves them against the abstraction (the bodies are
UNCHANGED — the count-form derivations move into two per-side glue lemmas),
and instantiates twice:

- identity: `ω = id`, glue from `hpsi_val`/`prune_slice_slot_eq_filter_count`
  (already toplevel) — `step_profile_mono` keeps its one-line block calls;
- σ: `ω = grp`, glue from `hpsiσ_val`/`hpsiσ_val_count` (already toplevel) —
  `step_profile_monoσ` is the same dispatch with σ preamble.

The σ-side ζ-minimality (window exclusion) follows from the interval
argument: members of an earlier group lie in `[count J, count(2t₀+1))`,
excluded by B3a; M1 (`mergedEntry_ge_of_members_ge`) converts member bounds
to merged-value bounds.  No second 2000-line proof: the σ rework is glue +
dispatch, per the plan's γ-entry fallback (now the main line).

**OMEGA-RESTATEMENT LANDED (ffd72f5..8564a05):** the whole B-phase now
speaks the slot-map language, exactly per the design note above, with two
refinements discovered in execution:
- the abstraction gained a THIRD strictness: right-anchored no-skip
  (`noskip_at`: `b < c` and the entry at `c` has rank `< k` ⟹ `ω b < ω c`)
  — monotonicity gives ≤ and the C1 singleton at the `< k` entry forbids
  equality.  This is what lifts the geometric count-orders (e.g.
  `count(2*child+1) < count(2t₀+1)`) to slot-orders anchored at a `< k`
  survivor — the hσlt window steps of the old B3b;
- the bundle is a STRUCTURE (`SlotMap ps k` with `ω`, `mono`, `noskip`,
  `noskip_at`; instantiations `idSlotMap` and `mergeSlotMap` — the latter's
  fields cite the standalone `mergeSlotMapω` facts), and the lemmas take the
  bundle plus a display-slice bridge pair (`D`, `hD_len`, `hrk`, `hD_le`) —
  identity: `D = normalize pr.slice`; σ: `D = mergeSlice` — so the witness
  rank steps are the only pipeline-specific rank content.

The landed shape: B2 `profileLEk_boundary_of_parent_lt_k` is PURE component
level (hu_lt + hmin_window hypotheses; even p's parenthood dropped); its old
(α)-(ζ) opening is the identity-glue `boundary_facts_of_survivor_slot` (∀-parent
form).  B3b `gek_regime_gap` derives its window steps from `noskip_at` at the
new geometric anchor `prune_survivor_rank_at_count` (the survivor's exact rank
at its σ-position), and its c₁-side exclusion from the pipeline prelude
`hpre_lt_k` (a <k slot has a <k pruned position in ω's image) plus the SHARED
classify/pinning core — which subsumed B3a `gek_no_lt_k_in_gap` (DELETED,
−190 lines).  B3c and the witness extractor (`survivor_slot_witness_ω`,
conclusion `z.val = ω σ(i)`) are bundle-form.  B4 `gek_seam_profileLEk` is a
thin dispatch over the bundle with the per-parent boundary-fact hypotheses;
the identity side instantiates it ONCE as `gek_seam_profileLEk_id` (the
C-lemmas and `step_profile_mono`'s h_gek consume this form, arguments
unchanged).  StepCtx: 1534 → 1563 lines with B3a gone.

REMAINING for the δ-phase (as of the σ-glue landing):
(1) the σ glue is LANDED: k-vs-K generalizations (mergedEntry_of_lt_k,
    mergeSlice_get_of_lt_k, mergeSlotMap, S1), the σ boundary glue
    (boundary_facts_σ_of_survivor_slot: M1 + S1 + noSkip_at at the anchor),
    the σ prelude (merged_prelude_of_lt_k: grp_surj + C1 + M1 + S1), and the
    σ seam adapter (gek_seam_profileLEk_σ, mirror of the _id form).  The σ
    floor helper is merged_normalize_rank_ge_k_of_group_ge (members ≥ k ->
    M1 -> merged value >= k -> S1 -> dense rank >= k; the only non-m member
    of the group is <k-unfree by C1, and the dichotomy at the anchor position
    is fresh-or-green = rank p or >= domRank).
(2) the σ C-cases are half-landed: survivor_slot_eq_grp_of_rightChild_sigma
    (the set-uniqueness of mergedSet slots: the <k survivor's group is a C1
    singleton, so the merged entry IS the pruned entry; the merged-normalized
    slice is disjoint + nonempty forces uniqueness), right_child_lt_k_step_sigma
    (the chain plumbing), right_child_ge_k_step_sigma (floor + the adapter),
    and left_child_lt_k_step_sigma (adjacency: u_lc = grp(count(2p)), ψ p =
    grp(count(2p+1)); the rank compare c1.rank(ψ p) < c1.rank u_lc is
    VALUE-based via normalize_rank_lt_iff on the merged slice: value(ψ p) =
    rank p exactly (C1 singleton), value(u_lc) > rank p (members all > rank p:
    singleton-forced ≥ k or fresh-or-green at the anchor), M1 gives ≥ rank p+1).
    DIFFERENT from the identity: the merged sets are UNIONS, so the adjacency
    argument uses the mgn-disjoint carry (posing uniqueness) rather than the
    slot-set equality directly.
(3) LANDED: `left_child_ge_k_stepσ` (dcf31ec).  All four σ C-lemmas now exist
    (`right_child_lt_k_stepσ`/`right_child_ge_k_stepσ` at 6f27233,
    `left_child_lt_k_stepσ` at 08ac674, `left_child_ge_k_stepσ` at dcf31ec).
    The C4-σ RC-nonempty branch does the monotone-adjacency dance + the σ
    right-child ≥k step at u_rc := ⟨grp aR⟩ (the ρ-coupling q_rc ∈ c₁.sets u_rc
    via mem_mergedEntry_s — the merged set is the UNION of the group members'
    sets, so the RC survivor's set-containment gives the ρ side directly);
    the RC-empty branch does the absorber (`prune_absorb_empty_rank_le`) + the
    fresh/green dichotomy at aL + the group floor helper + the σ adapter at
    J = 2p.
(4) LANDED: step_profile_monoσ (6b7a892) — the σ D1 step-part over
    macroStateSeqσ/profileAtσ: merged-normalized bridges (definitional
    through macroTransition/transSliceM/stepMergeSpec), the ψσ-package, the
    per-position below-rank quiet (v < c.rank j is an old rank by the σ rank
    density whose RC survives since v < k ≤ domRank), the ρ-coupling via the
    union-form merged-set transport, dispatch over the four σ C-lemmas.
    hmono_stepσ (f278b3d) — the thin wrapper (the reducedSucc-leftUnion
    position-monotonicity argument is strategy-independent).
    NOTE: the hψσ-family's h_val hypothesis was WEAKENED to the per-position
    below-rank quiet (v < c.rank j); the full 'every v < k occurs as a pruned
    rank' form is false in the A = ∅ regime (domRank defaults to 2|Q|+1), but
    the family only ever instantiates it at v < c.rank j, which is
    unconditionally derivable.  No external callers existed.
(5) REVISED ζ-ORDER (Sep 21 2026 — migration does NOT come first).
    Discovery: the main `soundness` theorem (Soundness:3240) still carries the
    three crutch hypotheses (hpool_ge_k/hfrozen/hk_pos at 3245–254), and the
    crutch discharge (the all-RC-nonempty regime kill / route (b) — the
    WP-D tail items 2–3) is still OPEN at the identity engine.  No
    unconditional `soundness'` wrapper exists yet.  Migrating now would
    migrate a conditional whose hardest obligations are still open, and the
    σ-general WP-D restatements would be wasted if route (b) changes their
    shapes.  The order:
    (5a) the crutch discharge at the identity engine (regime kill / route
    (b)) — the LAST mathematical piece.  Note: route (b) works for ANY
    admissible engine (the per-transition layer matches at both engines and
    is strategy-parametrized), so it is engine-independent in statement;
    (5b) then the migration is mechanical: the σ per-transition layer is
    complete and room-free; the engine-specific facts need σ-general
    restatements of ~5 lemmas (macroStateSeqσ-forms of the
    exists_domRank_k consumers, the priority parity, the green-i.o.);
    (5c) the zombie-cleanup of the identity copies only after (5b) (the
    identity engine is the WP-C packaging target — a DPA construction
    needs a definable engine, e.g. max-collapse or the identity instance).


**PHASE PROGRESS (live):**
- G-phase LANDED (ebb4794, 76c61e1): the generic helpers — `last_nonempty_before`
  (the absorber idiom, 4 sites), `pruned_survivor_of_nonempty` (2 sites),
  `consolidated_green_floor` (5 sites), `prune_slice_get_set_injective`,
  `lc_rc_survivor_positions_adjacent` (2 sites), `stepWindow_rank_ge`,
  `rankProfileOf_eq_of_mem` (4 sites), `pairwise_set_entry_eq` (5 sites).
- Shrink-phase LANDED (f66bbd0, 37e5b6d, 76c61e1): `step_profile_mono` consumes
  the standalone `hpsi`-family (the 260-line local ψ-block collapsed), the
  absorber dances, the adjacency blocks, the green floors, the idxOf plumbing.
  The monolith: 2000 -> ~1550 lines, and −500 of duplicated idioms.
- Hardening LANDED (8f57c6e): the seam floor is DENSITY-FREE at the lemma
  level — `normalize_rank_ge_of_quiet` (the slice-level core: value ≥ k +
  the quiet-values occurrence + rank distinctness ⟹ dense rank ≥ k, k distinct
  witnesses strictly below) replaced `ns_rank_ge_k_of_pruned_ge_poolSize`
  (deleted); `prune_survivor_rank_ge`'s interface is the quiet-values fact
  (`hquiet`), its body collapsed to `pairwise_set_entry_eq` +
  `consolidated_green_floor` + the core; `macroStateSeq_quiet_of_rank_ge`
  packages the identity-side quiet-supplier (the ONLY place the old names'
  density is consumed — in the σ rework the bundle supplies the same fact from
  the σ-component's own normalize-density, so the floor assumes nothing about
  the old side); `h_classify`'s poolSize atom normalized to the component
  parameter (the omegas see one atom).
- B-phase + δ-phase + σ C-suite LANDED (see the WP-M section's phase notes
  above and the Sep 16–21 notes): the `StepCtx` bundle (B1–B4 verbatim moves),
  the ω-restatement (ffd72f5..8564a05), the σ glue + all four σ C-lemmas
  (6f27233/08ac674/dcf31ec), D2 `step_profile_monoσ` (6b7a892), D3
  `hmono_stepσ` (f278b3d).
- NEXT (the WP-D tail): ~~route (b) step 7 — the lex-case of the level-passing
  lemma~~ (SUPERSEDED — the route-(b) structural half was deleted as redundant
  at 7ea0727; `profileLEk_mono_level` from 161b8b3 is canonical)~~, the regime
  kill, the unconditional `soundness'` wrapper~~ — **ALL DONE (Sep 25):**
  `hpsi_rankProfile_eq` (1d6a503), the regime kill `poolSize_ge_k_eventually`
  (07da6a9), and the unconditional `soundness'` (bd87de9).  The crutch
  discharge is COMPLETE at the identity engine — the last mathematical piece
  of the WP-D tail.  REMAINING (per the revised ζ-order, Sep 21): the
  σ-migration deep half (step3_4_combinedσ / the hk_le_card route — NOTE:
  red_ne_empty_io's arity-doubling route is FALSE at σ, coalescing merges
  shrink arity with red = ∅), the congruence bridge (macroStateSeqσ at the
  identity strategy = macroStateSeq), then the ζ-phase zombie cleanup of the
  identity copies.

**Migration phases (each ends with a green build + its own commit; nothing is
broken mid-phase):**

1. **G-phase** — land G1–G7 as standalone lemmas (pure additions; change
   nothing else). Verify green, commit.
2. **Shrink-phase (identity)** — refactor `step_profile_mono` to consume
   G1–G7 + the EXISTING hψ-family (`hpsi,hpsi_val,hpsi_pr_lt,hpsi_s,
   hpsi_r_exact,hpsi_pos_lt,hpsi_rank,hpsi_parent`): the local ψ-block
   (P2, P4) collapses to applications; P2's h_classify replaced by
   calls to `pruned_lt_domRank_origin` (wrapped as a 1-liner);
   `h_norm_lt_iff`/`h_norm_le_iff` rebuilt from the existing normalize-iff
   lemmas (they ARE already the standalone ones — drop the local reinstantiations).
   The proof shrinks ≈500 lines BEFORE any extraction starts, validating
   every interface against the identity context. Green, commit.
3. **B-phase** — define the `StepCtx` structure; instantiate it identity-side
   in `step_profile_mono`; move B1..B4 blocks out as standalone lemmas
   against the bundle (verbatim bodies, rewired names), refactor `h_gek`
   into the master call. Per-block green commits (B1, then B2, then B3a,
   then B3b, then B3c, then B4).
4. **δ-phase** — S1 + S3 + M1; the σ-`StepCtx` instantiation;
   the per-side glue for the slot-vs-position sites; D2 (`step_profile_monoσ`)
   + D3 (`hmono_stepσ`). Green, commit.
5. **ζ-phase** — cleanup: delete dead locals, dedupe leftovers, 0 warnings,
   PLAN status update.

**Guardrails (from the session gotchas):**
- No `set` of fvars needed downstream; bound-transports via explicit
  `hbnd`-style helpers in BOTH forms (`grpMax+1` for Fin args,
  normalize-length for getElem bounds).
- `mergedEntry`'s `k`-parameter instantiates to the SPEC's domRank —
  conversions via omega at the edges only.
- get↔getElem: keep ONE form per lemma statement.
- No blanket renames; one lemma at a time; build after each.
- The bundle structure: FLAT fields only (no default-fields that need tactic
  proofs inline); derived facts (h_norm_lt_iff etc.) rebuilt INSIDE the
  consuming lemma from bundle fields (≤10 lines each).
- The `est.` column is a hard budget: if a block's first draft exceeds ~200
  lines, split it further along its own greek-letter seams, don't push it with
  `maxHeartbeats` band-aids.

### M4.4b-1/2 (the per-step `<k` transport bridges) — LANDED
- `mergeSlice_dense_rank_eq_of_lt_k` (Pipeline.lean, after
  `normalize_order_respecting`'s region): a `< k` position's dense rank is
  IDENTICAL in the merged-normalized and plain normalize outputs — all `< k`
  groups are C1 singletons so each `< k` rank is its own group's inf, every
  `≥ k` group-inf stays `≥ k`, hence the counts below a `< k` rank coincide.
  Proven by applying `normalize_dense_rank_eq_of_lt_k` to BOTH slices with
  `mergeSlice_ranks_nodup` as the `h_inj` supplier and a pigeonhole
  (`range k ⊆ merged <k ranks`) for the frozen count.
- `mergedEntry_rank_eq_of_lt_k`: the `<k` corollary of `mergedEntry_of_lt_k`.
- `mergeSlice_trans_lt_k_get`: the combined per-step transport — a `< k`
  position's entry survives merge+normalize with its SET exact and its dense
  RANK unchanged. Stated at the PURE MergeSpec level (no strategy/step/prune
  in the signature) — the engine instantiates it with
  `σs.choose (prune (step …)).slice … ` over the pruned slice and gets the
  `transSliceM`-form definitionally.
- **Consequence (the architecture for the remaining engine rework):** the
  σ-component's `< k` region IS the identity component's `< k` region
  reindexed by the slot map (same sets, same ranks, same relative order) —
  so `kcut(profileAtσ i) = kcut(profileAt i)` is the target invariant; the
  σ-general soundness then reduces to the already-proven identity soundness
  modulo the slot-map reindexing. The ψM-transport in `step_profile_mono`
  composes `mergeSlotOf σ'` with the identity ψ and applies
  `mergeSlice_trans_lt_k_get` for sets+ranks; the `≥ k` seam facts come from
  `mergedEntry_rank_lt_iff_exists_lt`.

### M4.4a (the σ-general construction-sequence foundation) — LANDED
- `macroStateSeqσ nba σ ms0 w htrans` (the strategy-parametrized sequence,
  Soundness.lean after `macroStateSeq_succ`) + `macroStateSeqσ_succ`,
  `macroStateSeqσ_poolSize_eq_arity`, `macroStateSeqσ_poolSize_le_card`.
- `macroTransition_Q_t_eq`: the σ-transition's `Q_t` is the merged-normalized
  slice's union — the merge only groups sets and `mergeSlice_union` keeps
  their union, so `run_containment`'s carrier argument transports verbatim →
  `run_containmentσ` + `profileAtσ` (the R5 rank-profile along the
  σ-general sequence — the form the σ-general soundness theorem consumes).
- **KEY INSIGHT 1 — density fails under merge; the sInf-bridge replaces it:**
  the identity engine's rank-density fact ("every `v < arity` is achieved")
  and its `h_arity_ge hsurj`-count machinery are FALSE σ-generally (merged
  ranks are group infs; values can vanish).  The σ-general k-cut argument
  consumes instead: `mergedEntry_rank_le_of_grp'` (sInf ≤ each member) and
  `mergedEntry_rank_lt_iff_exists_lt` (merged rank `< k` iff some member
  `< k`) — both in Pipeline.lean next to the M4 block.
- **KEY INSIGHT 2 — merged ranks are distinct WITHOUT rank-ordering:**
  distinct groups' infs are infs over disjoint positions, so
  `mergeSlice_ranks_nodup` / `mergedEntry_rank_ne_of_ne` inherit the pruned
  ranks' pairwise distinctness — this is the `h_inj` supplier that lets the
  normalize machinery (`normalize_rank_lt_iff`, `normalize_rank_injective`,
  the dense-rank facts) apply to the merged slice.
### M4.4b-3 (the engine-facing σ-general ψ-family) — LANDED
- `stepMergeSpec` (the strategy's MergeSpec for one step), `hpsiσ` (the
  slot-map image of the `rc_survives_position` witness), `hpsiσ_val`,
  `pruned_ranks_dense_of_lt_k`, and **`hpsiσ_trans_lt_k`**: at the slot-map
  image, the merged-normalized transition slice carries the right child's
  SET exactly and the same dense RANK as the identity pipeline.  This is the
  per-position engine fact — the σ-general `step_profile_mono` composes it.
- Extracted `filter_lt_length_ge_of_dense` (the frozen-count pigeonhole) and
  stripped the vestigial `hfrozen` hypothesis (it was never used in
  `normalize_dense_rank_eq_of_lt_k`'s body) from three lemmas.
- **NEW GOTCHAS (for the engine-rework agent)**: `simp only [hj]` on a
  getElem-index equation GENERALIZES the dependent bound proofs but inserts
  `Eq.mpr` casts that BLOCK the subsequent `exact` (transport poison) — the
  working route is term-level: `rfl`-bridge getElem↔List.get, then
  `congrArg (l.get) (Fin.ext hj)` to move the Fin index (the Fin's type is
  constant, so no motive issue), then `rw` the WHOLE PreEntry value via
  `congrArg (fun e : PreEntry Q => e.s)`.  Also confirmed again: `set`-fvars
  are OPAQUE to defeq when the goal was stated with explicit forms —
  instantiate helper lemmas with the EXPLICIT terms, not the set-fvars.
- `hpsiσ_pos_lt` LANDED (0165139): strict ψσ monotonicity on `< k` positions
  (rc_pos_monotone + mergeSlotOf_le + mergeSlotOf_inj_of_lt_k), plus
  `rc_survivor_rank` extracted (the survivor's pruned rank is the old rank).
  The σ-ψ-family is COMPLETE: map, value, set+rank transport, monotonicity.
- `hpsiσ_rank` LANDED (c0fc8cf): the σ-family's rank bound (σ-rank at ψσ j ≤
  the old rank, via hpsiσ_trans_lt_k + normalize_dense_rank_le +
  rc_survivor_rank).  **The σ-ψ-family now mirrors the identity family
  completely**: map (hpsiσ), value (hpsiσ_val), set+rank exact
  (hpsiσ_trans_lt_k), strict monotonicity (hpsiσ_pos_lt), rank bound
  (hpsiσ_rank).
- `hpsiσ_trans_lt_k_rank_lt_iff` / `_rank_le_iff` LANDED (5b3a033-line /
  bd1dd7e): the σ-versions of the engine's `h_norm_lt_iff`/`h_norm_le_iff` —
  for `< k` positions the merged-normalized ranks order exactly as the old
  ranks (the count-equality chain + `normalize_rank_lt_iff` +
  `rc_survivor_rank`, bridged through one get-form iff).
- `hpsiσ_parent` LANDED (f8e1052): the identity proof's `h_ψ_parent`
  transplanted through the merge — the σ-parent of a ψσ-image slot is the
  ψσ-image of the old parent.  None-case: the would-be σ-parent z' has a
  smaller σ-rank, hence (the dense-merged-value mirror `normalize_mergeSlice_rank_lt_iff`)
  a smaller merged rank than the `< k` slot of j, hence its group contains a
  `< k` member (the sInf bridge `mergedEntry_rank_lt_iff_exists_lt`), which
  classifies via `pruned_lt_domRank_origin` as an old rank `c.rank m`
  (fresh ranks are `≥ poolSize > c.rank j`, contradiction); the merged ranks
  being distinct (`mergedEntry_rank_ne_of_ne`) force `z' = ψσ m`, so
  `ψσ j < ψσ m` gives `j < m` and `parent_none_no_smaller` contradicts the
  mirror.  Some-case: `parent_eq_some` with `hpsiσ_pos_lt`, the merged-value
  ordering mirror, and the same classify-based minimality.  Shared machinery
  extracted inside the proof: `hbnd`/`hbndg` (the arity transports in both
  bound forms — the component arity IS the merged-normalized length by rfl),
  `hmerged_at` (the C1 singleton at ψσ slots), `hc1` (the C1 transport: a
  slot's merged value is the pruned rank of any `< k` member of its group),
  `hslot_image` (the slot-map image from the merged-value equality).
  GOTCHA: the mergedEntry lemmas' `k`-parameter instantiates to the merge
  spec's domRank (`stepMergeSpec : MergeSpec ps (prune ...).domRank`), so
  their hypotheses are `< domRank` — `< k` facts convert via
  `k ≤ domRank` (omega) on the way IN and back via the C1 equation on the
  way OUT.
- Remaining: the `step_profile_mono` σ-rework over `profileAtσ`.  The
  ψ-block (~90 lines of local ψ-facts in the identity proof) is replaced
  wholesale by the hpsiσ-family applications.  The rest is mechanical
  fact-swapping: the ≥k seam facts come from `mergedEntry_rank_lt_iff_exists_lt`
  (a group with all members ≥ k has merged rank ≥ k) and the general bound
  `#{merged ranks < v} ≤ #{pruned ranks < v}` (the coalescing drops
  non-minimal members; equality holds below k by C1 singletons — the
  count-equality lemma).  The 20 `(identityMergeStrategy Q)` insertions
  revert mechanically.  `normalize_mergeSlice_rank_lt_iff` + `hpsiσ_val_count` LANDED (928484d):
  the dense↔merged-value ordering mirror (the value bridge the σ-parent
  argument's none-case consumes: a slot with a smaller dense rank than a
  `< k` slot has a `< k` merged rank, hence contains a `< k` member by the
  sInf bridge) and the ψσ count-identity (the σ-version of the `hψ_sigma`
  count machinery, the slot-map image of `prune_slice_slot_eq_filter_count`,
  transported through the plain grp function by Fin.ext).
  ALL-INGREDIENTS-BUT-ONE are proven and committed.  The one missing
  ingredient is the ψσ-parent correspondence (the identity proof's
  `h_ψ_parent`, ~60 lines) — the transcription cannot start until it is
  proven.  Its route is fully specified: the none-case routes through
  `normalize_mergeSlice_rank_lt_iff` (σ-rank(z') < σ-rank(ψσ j) implies
  merged(z') < merged(s(j)) < k, so the C1 singleton classify applies); the
  some-case is `parent_eq_some` with the ψσ ordering + rank mirrors.  GOTCHA reminders for that rework: simp-only on
  index equations casts (use the congrArg/Fin.ext term route); set-fvars are
  opaque to defeq (instantiate with explicit terms); get↔getElem needs the rfl
  bridge (the elaborator normalizes List.get statements to getElem form —
  state iff-bridges in ONE form and reuse); strict `<` is not defeq to `≤`
  (bridge with Nat.le_of_lt).

- **M1 ✅ LANDED** (Pipeline.lean, section "The general merge"): `MergeSpec`
  (representation NOTE: monotone group-label function `grp : Fin ps.length → ℕ`
  with `mono`/`start0`/`noSkip` instead of the boundary-list — contiguous
  grouping = mono + noSkip; C1 = `lt_k_single`, C2 = `eq_k_right`),
  `MergeSpec.grpMax`, `grp_surj` (discrete intermediate-value walk over
  `Finset.max'`), `mergedEntry`/`mergeSlice` (union + `sInf` of ranks),
  the M1.3 lemma set (`mergeSlice_length/getElem/mem_mergedEntry_s/
  mergedEntry_rank_mem/keeps_nonempty/pairwise_disjoint/mergedEntry_of_lt_k`),
  `identityMergeSpec` + `mergeSlice_identity` (proved, NOT rfl — the
  regression gate).
- **M2 ✅ LANDED**: `MergeStrategy` (choose : ps → k → G → 0 < ps.length →
  MergeSpec ps k — G is needed by the Safra variant), `identityMergeStrategy`,
  `msComponentTransition` takes σ and builds
  `preSliceToComponent (normalize (mergeSlice …))` with the M1.3 lemmas
  replacing the two rfl-collapses; `transSliceM` names the merged-normalized
  tail; `macroTransition` is σ-general.
- **REGRESSION GATE ✅**: `macroTransitionMS` — the identity pipeline stated
  DIRECTLY on the pruned-normalized slice (rfl-transparent rank fact
  `macroTransitionMS_rank_eq_r`); `macroStateSeq` routes through it; the
  whole soundness engine compiles UNCHANGED on it.  The full project builds
  green, 0 sorries.
- **M5.2 ✅ LANDED** (maximal collapse, det:1264–1268): `GroupAdmissible`
  (C1/C2 for an interval `[a,b)`, Fin-indexed) + `GroupAdmissible_singleton`;
  `groupEnd` = the largest admissible end (`Nat.findGreatest`, `open
  Classical` scoped in `section MaxCollapse` so the def+lemmas share the
  instance) with `groupEnd_le`/`groupEnd_spec` (admissible when nondegenerate
  + maximality)/`groupEnd_ge_succ` (≥ a+1 from the singleton group);
  `maxEnds` (e₀ = 0, e_{j+1} = groupEnd eⱼ) with `maxEnds_le`/`maxEnds_eq_len`
  (flat once it reaches `ps.length`)/`maxEnds_ge` (min j length ≤ eⱼ)/
  `maxEnds_mono`/`maxEnds_len_of_ge`; `maxGrp` = the greedy label (`Nat.find`:
  the least j with i < e_{j+1}; **takes `i : Fin ps.length`** — the ∃-witness
  needs `i.isLt`) with `maxGrp_spec_lt/ge` and the charac-iff; and
  `maxCollapseSpec` (mono by the interval-structure + `maxEnds_mono`; start0
  via `maxGrp_zero`; noSkip by the two find-witness cases; lt_k_single via
  `GroupAdmissible`'s C1 (the interval collapses to `[e_g, e_g + 1)` so both
  i and l equal `e_g`); eq_k_right via C2 + by_contra) + `maxCollapseStrategy`.
- **NOT LANDED (the remaining WP-M mass):**
  - M4.4 (the engine migration — the remaining M4 mass): the M4.1–M4.3
    slot-map lemmas are LANDED (committed 4797f86: `mergeSlotOf` into the
    merged-slice length space, `mergeSlotOf_le`, `mergeSlice_get_of_lt_k`,
    `mergeSlotOf_inj_of_lt_k`, `mergedEntry_rank_eq_k`).  The engine-side
    rework of `step_profile_mono` (Soundness.lean:1853) then proceeds fact by
    fact — the current identity-pipeline facts and their merge-transports:
    * `h_ψ_s`/`h_ψ_r_exact` (the pruned entry at `ψ j` = rightChild with the
      old rank): transport VERBATIM through `mergeSlice_get_of_lt_k` — the
      merged entry at `ψM j := mergeSlotOf σ (ψ j)` IS the pruned entry at
      `ψ j` (C1 singleton group), so set AND rank are preserved with
      EQUALITY (stronger than the current ≤).
    * `h_ψ_rank` (the ≤ rank drop): for `< k` positions this becomes an
      EQUALITY via the same route; keep the ≤ statement for the shared form.
    * `h_ψ_pos_lt` (strict position monotonicity): `mergeSlotOf` is only
      monotone (≤) in general, but `< k` positions sit in SINGLETON groups
      (C1), so `mergeSlotOf_inj_of_lt_k` + `mergeSlotOf_le` give the strict
      `<` on the merged slots.
    * the ≥k seam (the RC/LC adjacency `u_rc = u_lc + 1`): becomes
      `mergeSlotOf σ u_lc ≤ mergeSlotOf σ u_rc ≤ mergeSlotOf σ u_lc + 1`
      (mono + noSkip) — the two cases (coalesced `=` vs separate `+1`) —
      this is where `step_profile_mono`'s k-cut argument needs the new
      case analysis.
    * the slot-σ counts (the `hcount_mono`/σ-atom machinery at
      Soundness.lean:2697): counts aggregate by group under the merge —
      restate against the merged slots.
    * the 20 `(identityMergeStrategy Q)` insertions from M2 revert to the
      σ-threaded forms mechanically once the engine facts transport.
  - M5: the Safra strategy (green-subtree intervals via `leftBound` + G) and
    the σ-general `macroStateSeq`/`soundness` packaging (M5.2 maximal
    collapse is DONE).
- **GOTCHAS hit this session (for the M4 agent)**: structure-field
  `by omega` does NOT see earlier ∀-binder hypotheses (postponed
  anonymous-constructor elaboration) — bind the hypothesis and reference it
  (`∀ (i) (h : …), grp ⟨i+1, h⟩ …`); `have`-fvars are OPAQUE to defeq (use
  the constructor literally when unifying getElem-index proofs);
  `rw` cannot rewrite under Fin-indices whose TYPE mentions the rewritten
  term (dependent motives) — either avoid the index-dependence or use
  `simp only` (which generalizes proof terms); `List.getElem_ofFn` takes the
  bound-proof explicitly; parameterize getElem-lemmas by their bound-proof
  so `rw` can match.
- **GOTCHAS from M5.2 (for the M5.1/M4 agents)**: `Nat.find`/`Nat.find_min`
  take the PREDICATE as an IMPLICIT — a bare `Nat.find (witness-term)` fails
  to synthesize `DecidablePred p` (the instance elaborates before the
  witness's type is known) — use the `@Nat.find (fun n => …) _ witness`
  form or pin the predicate via the expected type; a `have h := lemma …`
  whose statement's implicit args (e.g. `k`) appear ONLY in the RESULT type
  fails to infer them — annotate the have's type explicitly; omega does NOT
  identify `f (m + 1 + 1)` with `f (m + 2)` (no congruence over function
  arguments) — bridge syntactic forms with a `have`-ascription (`h' : f
  (m+1+1) … := h` is accepted by DEFEQ); omega does not propagate an
  index-equality (`a = 0`) into the atom `f a` — rewrite the goal first
  (`rw [Nat.le_zero.mp hab]`); `induction hab` where `hab : a ≤ b`
  GENERALIZES a and b and mangles the IH-linkage — induct on the larger
  index with the smaller fixed, then case-split `a = b+1` vs `a ≤ b`;
  `rw` auto-closes the refl-goal it produces (drop the redundant
  `exact le_refl`); structure-instance field goals mention earlier fields
  via INACCESSIBLE fvars (`ps_ne` is NOT a usable identifier) — pass `_`
  and let unification instantiate, or state a helper taking the Fin-element
  explicitly (`maxGrp_zero hne _ rfl`); the same unifier-vs-omega gap means
  atom-bridging haves (`hmgrfl : maxGrp i = Nat.find … := rfl`) are needed
  before `Nat.find_min`'s side conditions.

## M.1 Core definitions (Pipeline.lean, new section after `merge`)

Grainsize: each item = one lemma/def + build + commit gate.

- M1.1 `structure MergeSpec (Q) (k : ℕ) (ps : PreSlice Q)` — fields:
  `ends : List ℕ` (interval RIGHT-BOUNDARIES, exclusive), `hfirst : ends ≠ []`,
  `hlast : ends.getLast hfirst = ps.length`,
  `hsorted : ends.Chain (· < ·)`, and the two constraint fields stated as:
  for every interval `[prev, end)` and every `l` in it with `ps[l].r < k`,
  `end = prev + 1`; and with `ps[l].r = k`, `end = l + 1`
  (i.e. `end - 1 = l` — exclusive-right-boundary convention). Choose ONE
  boundary convention and keep it; it is the representation a simpler agent
  owns for the rest of WP-M.
- M1.2 `def mergeSlice (σ : MergeSpec Q k ps) : PreSlice Q` — over each
  interval: `sets := ⋃ members .s`, `r := min members .r` (via List minD).
- M1.3 Proofs on mergeSlice (generic over σ):
  - `mergeSlice_length : (mergeSlice σ).length = σ.ends.length`
  - `mergeSlice_s/r : ((mergeSlice σ)[i]).s/r = …` (membership/union/min)
  - `mergeSlice_keeps_nonempty` (sets in ps nonempty ⟹ union nonempty)
  - `mergeSlice_pairwise_disjoint` (ps pairwise-disjoint ⟹ groups pairwise-
    disjoint; unions of disjoint contiguous blocks are pairwise disjoint)
  - `mergeSlice_singleton_of_rank_lt_k : ps[l].r < k → ∃! j, merged[j].s =
    ps[l].s ∧ merged[j].r = ps[l].r` (∃! position with unchanged set/rank)
  - `mergeSlice_rank_eq_min_of_group`, and membership:
    `∀ e ∈ mergeSlice σ, ∃ group …` (surjectivity of grouping).
- M1.4 `def identityMergeSpec` (all singletons) + its constraint proofs; and
  `mergeSlice_identity : mergeSlice identityMergeSpec = ps`.  **Gate:** this
  must be an `rfl`-free lemma (prove it); it unlocks the seam regression.

## M.2 Seam integration (the ONLY mutation of existing code)

(Verified audit: prior notes said "4 rfl-collapse spots"; there are exactly
TWO — at Pipeline.lean `msComponentTransition`, lines ≈5610 (`h_norm`) and
≈5622 (`hmg_pair`). Everything downstream never mentions `merge`.)

- M2.1 In `msComponentTransition` (Pipeline.lean:5598–5636): add parameter
  `(σ : MergeSpec Q pr.domRank pr.slice)`, replace `let mg := merge pr.slice`
  by `let mg := mergeSlice σ`, replace the two `rw [show mg = pr.slice from
  rfl]` collapses with the M1.3 lemmas, and change the RESULT TYPE to
  `Component Q (normalize (mergeSlice σ)).length`. Keep arity/poolSize wiring
  exactly as it reads today with `normalize_length` rewriting.
- M2.2 Introduce `mergeSlice` everywhere the text `(normalize (prune (step
  …)).slice)` denotes the POST-merge component (the M.3 audit buckets below).
  **Do NOT blanket-search-replace**: bucket (a) pre-merge `pr.slice` uses
  (facts about step/prune outputs — LEAVE ALONE), bucket (b) post-merge
  component positions/ranks (CHANGE to the merged slice). The telling rule:
  anything describing the NEW component `c_{i+1}` (positions Fin arity,
  `ns`, the hpsi/ψ family, adjacency of survivors after grouping) is (b);
  anything about step-entry shape/classification/fresh-vs-original ranks
  (B3, `leftChild_rank_is_fresh`, `pruned_lt_domRank_origin`, domRank,
  green) is (a).
- M2.3 Sweep the 2 remaining occurrence buckets via M.3 audit list; each edit
  compiles before moving on, or reverts. Regression gate: instantiate
  σ := identityMergeSpec and require `lake build` green with the CURRENT
  theorem set intact (old names aliased to the identity case). M1.4's
  consistency lemma is what makes the regression compile.

## M.3 Bridge surface (post-merge positions) — audit list

Verified occurrence counts (this Sunday's state) an agent works through
top-to-bottom:
- `'(normalize (prune (step nba'` — 114 textual occurrences
  (Pipeline.lean 5, Hpsi.lean 42, Soundness.lean 67). EACH needs bucketing:
  type-level arity of the new component → merged form; anything indexing
  positional slots in the NEW component → merged form with slot-bridges.
- `pr.slice` — 190 occurrences (148 in Soundness): mostly bucket (a); tag
  and leave. Where it denotes the pre-normalize input (`ns := normalize mg`)
  switch to `mergeSlice σ`.
- `hns_len` (15 × Soundness): currently `ns.length = pr.slice.length`;
  becomes `ns.length = (mergeSlice σ).length`; downstream uses via
  `▸`/`rw` continue to work.
- `macroTransition_rank_eq_r` (13×): restate against merged slice.
- `hc_i1_arity` (12×): arity = merged-normalized length.

## M.4 Position-map migration (the WP-M3 heart, Soundness/Hpsi)

The soundness engine maps old rank-names to NEW component positions. Under
merge, positions shift by group compaction; define and prove:
- M4.1 `mergeSlotOf : Fin pr.len → Fin mg.len` (group index of a position),
  its monotonicity (`StrictMono`), its surjectivity onto group minima.
- M4.2 `< k` invariance: for j with `ps[j].r < k`,
  `mg[slotOf j].s = ps[j].s ∧ mg[slotOf j].r = ps[j].r` and slotOf is
  INJECTIVE on such j.
- M4.3 Rank-k slot: `mg[slotOf (rank-k position)].r = k` and the k-entry is
  the rightmost member of its group (C2): ... used only at the end (WP-E),
  record as `@[simp]`-ready fact.
- M4.4 Re-express the ψ-family and the slot-σ counts in terms of slotOf;
  rewrite `hpsi_val`'s downstream uses once, propagation-checked by build.

## M.5 Strategies + packaging

- M5.1 `safraSpec`: groups = complete subtrees of green ranks, using
  `leftBound` (already exists in MacroState.lean, det:508-direct) and prune's
  green set. Prove C1/C2 (green ranks are not < k by definition of
  domRank ⟹ never hit C1; C2 vacuous for subtree-collapses — VERIFY THIS
  against the figure in the thesis before proving).
- M5.2 `maxCollapseSpec`: greedy left-to-right maximal intervals satisfying
  constraints; prove C1/C2 directly from the greedy invariant.
- M5.3 Instantiate the top-level `soundness` statement parametrized by a
  strategy σ : ∀ step, MergeSpec of that step's (slice, domRank); specialize
  to all three; note in docstrings which preprint behavior each yields.

## Guardrails (must hold at every gate)

- Build to `/tmp/build_check.log`, count errors with grep, ~2 min per cycle.
- Never `lake clean`; commit only green states (pre-commit runs the full
  build + 0-sorry guard — use `--no-verify` only when the hook would re-run
  an identical full build).
- New lemmas live next to the lemmas they generalize; keep the thesis
  det:line references in docstrings.
- Do NOT weaken/delete existing theorem statements; the identity-merge
  regression theorem must remain stated identically (via M1.4 unfolding).
- omega-atom gotchas that bit this session (record them in the plan):
  ascribe `have` with the exact let-bound atom form when the goal/hypothesis
  disagree about `pr.slice` vs expanded `(prune (step …)).slice`; derive
  `(c.rank j : ℕ) < poolSize` via `(c.rank j).isLt` with a written
  ascription after rewriting by the `poolSize = arity` bridge.

# WP-D — CURRENT EXECUTION PLAN (Sep 12 2026; supersedes all earlier WP-D notes; the route-(b) state is carried by the Sep 21/22 notes near the end of this file)

This section is authoritative for the WP-D structure; the LIVE route-(b) workstream state is in the Sep 21/22 notes near the end of this file. Everything below `# ARCHIVE` is history.
Build/test discipline per `AGENTS.md`: one lemma at a time, build after every
edit (pipe to `/tmp/build_check.log`, grep counts), never `lake clean`, commit
green states.

## 0. What exists NOW (green, committed)

`soundness` (Soundness.lean ≈3990) proves, for an accepting run:

    ∃ m, (∀ j, ∃ i ≥ j, priority i = m) ∧ Even m ∧
      ∀ m' < m, ∃ i₀, ∀ i ≥ i₀, priority i ≠ m'

under FIVE hypotheses on k (exact current signature):

    (hdomrank_ge_k : ∃ N, ∀ i ≥ N, k ≤ (prune (step nba …i… (w i))).domRank)   -- (E1)
    (hpool_ge_k    : ∃ N, ∀ i ≥ N, k ≤ (macroStateSeq …i).poolSize)           -- room, crutch
    (hfrozen       : ∃ N, ∀ i ≥ N, k ≤ #( pruned-slice entries with .r < k )) -- room, crutch
    (hk_pos        : 1 ≤ k)
    (hk_hits       : ∀ d, ∃ i ≥ d, (prune (step nba …i… (w i))).domRank = k)  -- (E2)

Inside, already assembled and GREEN:
- `exists_domRank_k` (≈3846): from the bounded domRank sequence extract
  k = smallest infinitely-occurring value, together with (E1) and (E2) —
  this is thesis det:1441 verbatim. Also `active_below_k_finite` (≈3885):
  (ACT) after N₁ no rank < k is ever green or red. These two are DONE and
  already in the shape the k-selection needs.
- k-never-red engine `h_kill_red_gen` (hoisted inside `soundness`):
  `∀ i ≥ i₀, domRank_i = k → k ∈ red_i → False` (thesis step 4, det:1523–1535).
  Body is one large proof; refactoring it into micro-lemmas is optional (it
  compiles); do not touch it unless its hypotheses change.
- `hgreen`: priority 2k appears i.o. — proven from (E2)-hits + engine +
  `hk_le_card : k ≤ 2|Q|` (derived at a red≠∅ step, via
  `domRank_le_poolSize_plus_arity_of_red_ne`, red≠∅-i.o. from
  `red_ne_empty_io`).
- Profile theory (ProfileTheory.lean): `kcut`, `kcutLast`, `profileLT`,
  `profileLEk`, `profileEqk`, `kcut_prefix_of_le`, `kcut_singleton`,
  `kcutLast_eq_mem`, `profile_stabilizes` (bounded + monotone ⟹
  eventually `profileEqk`), plus `profileAt_hbounded` (Soundness ≈504).

## 1. Thesis mapping (det:1423–1537) — the authoritative decomposition

Thesis: pᵢ = rank profile of the run state's position = its ancestor chain
(read rootward), cᵢ = cut_{kᵢ}(pᵢ), kᵢ = dominating (minimal active) rank of
transition i, k = min infinitely-often kᵢ.

1. (det:1454–1496) Per transition: pᵢ ⪰_{kᵢ} pᵢ₊₁ ("cut cannot get worse").
   Facts used: no rank < kᵢ active (definitional from min Aᵢ); prune removes
   some rank ≥ kᵢ; merge/prune never touch ranks < kᵢ; normalize is
   order-preserving rerank (only closes gaps).
2. (det:1498–1504) Level-passing: past N₁ (no domination below k), kᵢ ≥ k,
   so ⪰_{kᵢ} implies ⪰_k (k-cut is a prefix of the kᵢ-cut); bounded patterns
   ⟹ eventually pᵢ₊₁ =_k pᵢ for all i > i₀. THE FIX K IS STABILIZED BEFORE
   ANY ROOM ARGUMENT — the thesis never assumes anything below k exists.
3. (det:1513–1522) mᵢ ≥ k for i > i₀: else a late q_F-visit (C1) either
   (a) makes mᵢ < k green — impossible by (ACT), or
   (b) lengthens the k-cut — violating step-2 stability.  Step 3 ALSO kills
   the small-arity regime (poolSize < k ⟹ mᵢ < k automatically).
4. (det:1523–1535) k cannot be red: overwritten ⟹ smaller green (impossible
   by (k),(ACT)); empty-kill ⟹ everything left of the rank-k slot empty, run
   state is not left of/in it, k not an ancestor of it ⟹ mᵢ > k, and the
   removal of k shifts all ranks > k down, contradicting step-2 stability.

## 2. Why our current formalization deviates (and why it's WRONG to keep)

**Author directives (binding, restated Sep 12):**
- NO assumption on concrete rank values. Ranks are arbitrary ℕs (gaps
  allowed); the ONLY structure is: ranks injective, decoded into a FOREST by
  the parent map (det:494–516: `parent i =` nearest `j > i` with
  `rank j < rank i`), plus the green/red/vanished bookkeeping per transition.
  The proof may never key off facts like "rank 0 exists", "the rightmost
  position is minimal", "names < k are exactly 0..k−1" — not even when they
  happen to be provable for the identity-merge construction, because the
  generalized (merge-parametrized) form breaks them (forest, gaps) and WP-M
  must inherit this proof.
- Allowed: properties that are THEOREMS of the pipeline (e.g. post-`normalize`
  names are dense 0..len−1 — `normalize`'s definition), used as derived facts.
- Forbidden as hypotheses: anything the thesis does not assume (in
  particular the "room below the cut" conditions).
- Formalize close to the thesis: small composable lemmas, one per thesis
  sentence; everything must follow from the dynamics of pattern
  stabilization under rank bookkeeping.

Our `hmono_step` (Soundness ≈1710, `set_option maxHeartbeats 800000`,
~1500-line monolith) proves per-transition `profileLEk k` under per-step
(hpool), (hfrozen), (hdom_i). The room crutches leak in at EXACTLY four
places:
- `h_classify` (≈1921): classifies pruned-slice entries with rank < k as
  *old right-child* entries via (hpool: k ≤ poolSize). In the small-arity
  regime a fresh left-child rank < k can survive quietly, so the
  classification is genuinely false without the regime kill.
- three calls `normalize_dense_rank_ge_of_frozen` /
  `prune_survivor_rank_ge` (≈2744, ≈3209, ≈3436, ≈3668): "consolidated rank
  ≥ k ⟹ dense rank ≥ k", proved by COUNTING ≥ k ranks below k (hfrozen).
  Thesis never counts in that direction: it only compares names via
  normalize order-respect.

hfrozen (≥ k distinct ranks below k present) is EXACTLY equivalent to
"arity ≥ k" *given post-normalize density*; both follow from step 3
(mᵢ ≥ k ⟹ the chain has an element ≥ k ⟹ arity > k; hpool follows since
poolSize ≥ arity). So the room crutches are NOT input assumptions — they are
outputs of step 3, and the proof order must be: per-transition (no room) →
stabilization → step 3 → room facts → engine.

## 2b. Generalizations the proof must survive (optimizations.tex, ch:optimizations)

The `opt:` citations in our code point to the thesis's optimization chapter.
Its first section (sec:modular_construction) generalizes the construction in
ways the soundness proof MUST already tolerate (this is why the author insists
on forest semantics and rank-agnosticism):

- **Global ranks over many components** (opt ≈150–160): a macrostate has
  m tuples, each with `αᵢ : [1..nᵢ] ↪ [1..n]` injective, and the images
  partition [n]. Our `Component` type (rank : Fin arity → Fin poolSize,
  injective) is already this general. Initial ranks are "arbitrary different
  ranks" (opt ≈201–204) — nothing may be assumed about concrete values.
- **relocate + buffer set** (opt ≈162–172): states reaching a foreign SCC
  are moved to a NEW RIGHTMOST set with a fresh LARGEST rank; such sets have
  no smaller-ranked position to their right, i.e. `parent = none` — they are
  ROOTLESS SIBLINGS. Quote (opt ≈166–172): a tuple represents "multiple such
  trees in an ordered forest". Consequence for the proof: there may be MANY
  parent-less positions with unrelated ranks; every chain/ancestor argument
  may use only "parent(j) > j and rank(parent j) < rank j", never "the"
  root, never rank values.
- **Global priorities** (opt ≈174–180): G and R are UNIONS over the
  components; k := min(G ⊎ R) (or |Q|+1) is the globally smallest event
  rank; priority 2k / 2k−1 as before. Correctness rests on one component's
  green-i.o./red-f.o. dominating the others through the global total order.
- **Soundness adaptation** (opt ≈279–294): an accepting run switches SCCs
  finitely often, hence is confined from some j on to one component's tuple;
  relocate "cannot make the rank-profile of states along the run worse after
  time j"; then the SAME lem:nba_to_dpa arguments run on that tuple's
  sequence. For us: the per-transition and k-selection machinery must be
  stated so that a later modular wrapper can confine to one component and
  reuse it verbatim.

Checklist for every lemma landed under WP-D: (i) no single-root assumption,
(ii) no concrete-rank fact (no "rank 0 exists", no "rightmost is minimal"),
(iii) no density assumption beyond theorems of `normalize`, (iv) no room
hypothesis. Facts (B1)–(B6) in §3 satisfy all four.

## 3. D1 — per-transition monotonicity without room hypotheses

**EXTRACTION STATUS (Sep 12, late):**
- `run_transition_position` (Soundness, before hmono_step) — the D1 prelude,
  extracted crutch-free: pos_i (idxOf), the p ≤ pos_i restricted-successor
  position, the setImage fact.
- `step_profile_mono` (Soundness) — the ENTIRE ~1900-line step-part of
  hmono_step, now a STANDALONE lemma: statement
  `profileLEk k (profileAt (i+1)) (rankProfile c_i p)` under
  (hdom, hpool, hfrozen, p, hp_reduced). `hmono_step` is a thin wrapper
  (preamble + step_profile_mono + profile_monotone + profileLEk_trans).
  Build green, 0 sorries.
- REMAINING DE-CRUTCH inside step_profile_mono (the room sites, by line):
  h_classify ≈1954 (he_lt_pool from hpool — replace by B3's
  `pruned_lt_domRank_origin` disjunction, exactly like the hpsi_parent
  rework); the survivor-FLOOR sites ≈2777, ≈3242, ≈3469
  (normalize_dense_rank_ge_of_frozen / prune_survivor_rank_ge with hfrozen_i)
  — these prove dense-rank FLOORS (k ≤ dense name), which B5 cannot replace
  directly.  **SEAM DESIGN (Sep 12, late — the count-up insight):** in the
  ≥k-seam (the boundary case m ≥ k), `arity ≥ k` is FREE: m is a chain rank
  and chain ranks are < arity (Fin bound), so k ≤ m < arity.  Consequently
  arity ≤ poolSize (rank injective into Fin poolSize), and in the seam the
  count-UP arguments are legitimate WITHOUT any density assumption:
  the old component's names are dense 0..arity−1 (a THEOREM of normalize),
  the k names 0..k−1 are quiet (no active < k) hence survive as pruned
  values with exact values (B2), and each is < poolSize ≤ the fresh slot's
  pruned value — so a slot whose pruned value is ≥ poolSize has ns-rank
  (dense name) ≥ k.  HELPER TO LAND:
      `ns_rank_ge_k_of_pruned_ge_poolSize` : in the ≥k-seam context
      (k ≤ m < arity ≤ poolSize), poolSize ≤ pr.slice[z].r →
      k ≤ (normalize pr.slice)[z].r
      (via: exhibit the k distinct quiet names 0..k−1 as pruned values below
      pr[z].r — old-name surjectivity + rightChild_rank_is_original +
      prune_preserves_low_rank_nonempty — then nodup counting).
  This helper replaces the floor sites WHERE THE SEAM GIVES arity ≥ k;
  h_classify's four callers: callers 1-2 close by omega (fresh value
  ≥ poolSize > old names), caller 3 VACUOUS (its slot's pruned value EQUALS
  an old name < poolSize, killing the fresh disjunct) — these three reworks
  are PREPARED (mechanical rcases + omega branches, drafted Sep 12 but
  reverted to keep the build green pending caller 4, see below).  The
  `hpool`-alias at ≈3185 dies with hpool itself.

  **DE-CRUTCH STATUS (Sep 12, final for the session):**
  - `prune_survivor_rank_ge` de-crutched (hk_arity+hsurj replace hfrozen;
    final step via `ns_rank_ge_k_of_pruned_ge_poolSize (Or.inl h_pr_ge)`),
    all three call sites updated — COMMITTED, green.
  - `kcut_append_lt` + `profileLEk_append_lt` landed in ProfileTheory —
    COMMITTED, green.  These make the LC-seam's chain-closing
    room-free: split on `k ≤ rank u_lc` — append_ge when ≥ k (the premise
    IS the case hypothesis, no floor needed), append_lt when < k (the cut
    lengthens; the premise from `Nat.not_le` + h_comp_lc_r).  The floor
    lemma `hu_lc_ns_r_ge_k` (and the helper's hk_arity problem there)
    becomes UNUSED.
  - STRUCTURE CLARIFIED: the LC-seam machinery (≈3270–3510) is the
    `rank p < k` sub-case (`hp_rank : rank p < k` in scope — this is what
    makes `h_pr_cmp`'s omega sound); the `rank p ≥ k` sub-case (≈3512+)
    goes through `h_gek` with `h_ge` and is already clean.
  - RESOLVED (Sep 12, night): the last room-use is GONE.  The rework
    eliminated h_lc_rank_ge_k/hu_lc_ns_r_ge_k entirely:
    (a) h_pr_cmp (rank p < pr[u_lc].r) is room-free by case-split on
        consolidation: e_lc.r = fresh ⟹ rank p < poolSize ≤ fresh;
        e_lc.r ≠ fresh ⟹ consolidated ⟹ green ⟹ ≥ domRank ≥ k > rank p
        (hp_rank).  The GREEN route needs no `e_lc.r < k` — the former
        hpool-based contradiction was unnecessary.
    (b) the h_app chain-closing splits on rank u_lc vs k directly:
        `profileLEk_append_ge` (≥ k keeps the cut) vs `profileLEk_append_lt`
        (< k lengthens the cut — the visit case).  NO floor lemma needed.
    (c) the ≥k-left RC-absent call's hu_ge (k ≤ ns[u_lc].r): the LC
        survivor absorbed the empty RC(p) entry (rank p < poolSize), so its
        value is not fresh ⟹ consolidated ⟹ green ⟹ ≥ domRank (Or.inl) and
        the seam helper with k ≤ arity := h_ge + poolSize = arity lifts it.
    Consequence: `hpool`/`hfrozen` are DROPPED from step_profile_mono,
    hmono_step and hmono_lemma (signatures + call sites + hfrozen_i have).
    The per-transition monotonicity (D1) is now room-free.  The room
    hypotheses still exist downstream ONLY in the step3_4 engine
    (normalize_dense_rank_ge_of_frozen at 669/5210, prune_survivor_rank_ge's
    remaining user), i.e. inside the D3 machinery where mᵢ ≥ k is
    legitimately an INPUT — the circularity is broken at the D1 level,
    which is what the thesis's proof order requires.

  **DE-CRUTCH STATUS (Sep 12, very late):** h_classify + all four callers
  LANDED (committed): the disjunction with no hpool; callers 1-2 omega,
  3 vacuous, 4 via `ns_rank_ge_k_of_pruned_ge_poolSize` with
  `k ≤ c_i.arity :=` (h_ge : k ≤ rank p) + `macroStateSeq_poolSize_eq_arity`
  (live components have poolSize = arity — the seam insight, now PROVEN
  usable) + hsurj (macroStateSeq_rank_density).  The ≥k sub-case's hfrozen
  floor in the (ζ)-block is replaced by the helper (with a pr.slice
  atom-bridge have).  REMAINING inside step_profile_mono:
  - ≈3343 the u_lc NS-floor (`normalize_dense_rank_ge_of_frozen … hfrozen_i`):
    mechanical — replace by the helper with `Or.inl h_pr_ge_k` and the same
    h_arity_ge/hsurj derivations (h_ge is in scope in the LC-seam).
  - ≈3570 the `prune_survivor_rank_ge … hfrozen_i` call (the RC-seam's
    h_rank_u_ge): mechanical — same replacement.
  - ≈3286 `h_lc_rank_ge_k`'s consolidation-branch uses `hpool` (e_lc.r < k ≤
    poolSize ⟹ e_lc.r ≠ fresh): THE LAST DESIGN POINT — in the regime the
    claim k ≤ e_lc.r can legitimately FAIL (the LC's fresh rank poolSize+p
    can sit below k with no trailing absorption), so the LC-seam needs the
    ⪯-downgrade path for that sub-case (the visit-with-fresh-rank<k case:
    the run's new bottom < k lengthens the k-cut — profileLT — the plan's
    §3 NOTE).  After these three, hpool/hfrozen are unused in
    step_profile_mono and DROPPABLE from its signature — breaking the
    room-circularity (D2/D3 then run crutch-free).

  **CALLER 4 / THE (ζ)-BLOCK — RESOLVED (the context has h_ge):**
  helper LANDED as `ns_rank_ge_k_of_pruned_ge_poolSize` (Pipeline, after
  rc_survives_position) with hypothesis `poolSize ≤ pr[z].r`; GENERALIZE it
  to the disjunction `k ≤ pr[z].r ∨ poolSize ≤ pr[z].r` (the proof's omega
  only needs the k quiet names 0..k−1 below the slot's value).  Then:
  - the ≥k sub-case of caller 4 (pr[j'].r ≥ k): the helper's Or.inl replaces
    `normalize_dense_rank_ge_of_frozen … hfrozen_i` — BUT only when
    `k ≤ c.arity` holds in context (hk_arity).
  - the < k sub-case's FRESH branch (pr[j'].r ≥ poolSize, < k): the helper's
    Or.inr gives ns[j'].r ≥ k — AGAIN conditioned on k ≤ c.arity.
  THE QUESTION: does the (ζ)-block (`hexcl_c1`, Soundness ≈2789) sit in a
  context where `k ≤ c_i.arity` is derivable?  The seam insight says YES iff
  the block is inside the m ≥ k case (m = the cut's boundary is a chain rank
  < arity, so m ≥ k ⟹ arity > k; the regime arity < k then EXCLUDES the
  whole ≥k-seam and only the m < k case remains).  If the (ζ)-block is NOT
  under m ≥ k, its claim may be FALSE in the regime (a fresh LC block can
  consolidate to its own fresh value in [poolSize, k) with ns-rank < k when
  arity < k) and the ≥k-seam analysis must be RESTRUCTURED (the plan's
  ⪯-downgrade): verify the enclosing case split of step_profile_mono around
  the WP-1/u_lc machinery before touching caller 4.  Do NOT land the
  h_classify swap until this is resolved — callers 1-3 alone break the
  build (caller 4 still pattern-matches the old conjunction).

Original plan text:

GOAL (new lemma, replaces the role of `hmono_step`):

    lemma profileLEk_step_domRank :
        profileLEk (prune (step nba c (w i))).domRank (profileAt …(i+1)) (profileAt …i)

    -- hdom at level kᵢ comes FREE: domRank ≥ domRank. Then level-pass:

    lemma profileLEk_step (hk : k ≤ domRankᵢ) :
        profileLEk k (profileAt …(i+1)) (profileAt …i)
    := profileLEk_mono_level hk profileLEk_step_domRank

   (`profileLEk_mono_level` = thesis det:1500–1503 "a ⪯_{k'} b ⟹ a ⪯_k b for
   k ≤ k'" — pure-list lemma over kcut/profileLT; grindable independently.)

Decompose the per-transition proof into micro-lemmas mirroring det:1454–1496
sentence by sentence — implement in Hpsi/Pipeline (statements below are
skeletons; exact signatures found during grind):

  (a) visit-side (det:1466–1477): for the run's transition ρᵢ → ρᵢ₊₁:
      - right branch (ρᵢ₊₁ ∈ RC(class of ρᵢ)): bottom rank unchanged
        (c-rank of the RC entry = old rank by `rightChild_rank_is_original`),
      - left branch (ρᵢ₊₁ ∈ LC): the new position is a NEW child of ρᵢ's
        position in the fresh rank-tree ⟹ chain strictly longer ⟹ profile
        strictly ⪯-better (`profileLT`),
      - ρᵢ₊₁ ∉ Δ-family of ρᵢ's set: predecessor at lower tuple index ⟹
        ⪯-strict via `rp_idx`-shaped comparisons.  (We have
        `reducedSucc_eq_leftChild_union_rightChild`,
        `run_containment`, `acceptingRun_trans`, and the position machinery
        from hmono_step's preamble — likely reusable verbatim.)
  (b) prune/normalize-side bookkeeping at level ℓ := domRankᵢ. The ENTIRE
      per-transition and step-4 machinery rests on six standalone facts
      (B1)–(B6) — each a small composable lemma using ONLY: rank injectivity,
      the parent decoding (forest), and green/red/vanished bookkeeping.
      NO concrete-rank facts, NO density assumptions, NO room hypotheses:

      (B1) quiet survival — EXISTS: `nonempty_of_rank_lt_domRank`,
           `nonempty_entry_survives_prune_rank_le` (Pipeline ≈3393),
           `surviving_rank_below_domRank_from_nonempty`, `rc_survives_position`.
      (B2) value preservation below ℓ — EXISTS (verified Sep 12):
           `prune_preserves_low_rank_nonempty` (Pipeline ≈4463): a nonempty
           entry with rank < domRank survives prune with EXACTLY its rank
           (any smaller consolidated value would be green < domRank);
           packaged positionally as `rc_survives_position_exact`. Do NOT
           re-prove; use these.
      (B3) — LANDED (Sep 12): `step_entry_shape` + `pruned_lt_domRank_origin`
           (Pipeline, after `surviving_rank_below_domRank_from_nonempty`):
           every step entry is a fresh-LC (rank ≥ poolSize) or old-RC
           (rank = c.rank p) entry; a pruned rank < domRank originates from a
           nonempty step entry, giving the disjunction with NO poolSize
           bound. Hence a fresh entry can never become the parent of an old
           entry (it is never a right-SMALLER neighbor), and never inserts a
           value ≤ an old value v (for the counting in B2/B5). This is the
           rank-agnostic replacement for `h_classify`'s regime-blindness.
      (B4) parent preservation below ℓ — LANDED (Sep 12), crutch-free:
           `hpsi_parent` (Hpsi.lean) proves
           `(hpsiComponent).parent (hpsi j) = (hpsi j) <$> c.parent j` for
           quiet j with NO hpool — the provenance classification inside was
           replaced by B3's disjunction (old case: parent_interval /
           parent_none_no_smaller; fresh case: poolSize > old names).
           Original statement was:
           for a quiet entry q (value < ℓ) its decoded parent is preserved
           by prune+normalize: parent(q) survives by (B1) (its value < q's
           value < ℓ), and no removed entry between q and parent(q) can have
           value < q's value (it would be a NEARER right-smaller neighbor,
           i.e. BE parent(q), which survives) ⟹ the nearest right-smaller
           among survivors is still parent(q). Fresh entries never intrude
           by (B3). Normalize preserves the value order ⟹ parent structure
           survives verbatim. (Grind target; statement on `Component` +
           the post-prune positions.)
      (B5) — LANDED (Sep 12): `normalize_dense_rank_strictly_lt_of_missing`
           (Pipeline ≈1384) — the unused `h_lt` (all values < length) was
           DROPPED: the counting (`List.length_le_of_nodup_bounded_missing`)
           only needs distinctness + the missing value, and h_lt genuinely
           fails for pruned slices (fresh LC values ≥ poolSize). Compose with
           `red_iff` (k red ⟹ k ∉ pruned values) at use sites. Original
           statement was:
      (B6) leading zone — likely NOT needed as a separate lemma: the
           k-never-red engine (`h_kill_red_gen`) already internalizes the
           step-4 positional argument with its own case analysis; B6 would
           only re-derive part of it. Revisit only if the D1 assembly gets
           stuck on the boundary case.

      With (B1)–(B4), the < ℓ part of the run's chain maps to the next
      component with IDENTICAL names and IDENTICAL parent structure — this
      is thesis det:1479–1485's "clearly the kᵢ-cut is not influenced",
      made precise without room assumptions. With (B5), the boundary/above
      part only improves (values shift strictly down when the boundary rank
      is removed) — thesis det:1485–1496.
  (c) normalize-side (det:1460–1465): reranking preserves order and may only
      lower names per position, never lengthens/shortens chains along
      surviving positions: chain along ancestors maps positionwise.
  (d) merge is identity (MSCI) — nothing to do.
  (e) assembly: kᵢ-cut comparison case split on mᵢ < kᵢ vs mᵢ ≥ kᵢ
      (boundary-shrink analysis of det:1485–1496, expressed with kcutLast).

NOTE on a subtle coloration issue a grinding agent must NOT "fix" by adding
hypotheses: in the small-arity regime (poolSize < k), a fresh LC rank below k
can enter the new chain (visit) — the k-cut then becomes strictly *longer*.
That is the ⪯-BETTER direction, so `profileLEk` still holds; any inner
equality claims (σ-position correspondence, cut-preservation) that the
monolith currently derives in that corner must be downgraded to ⪯-claims or
case-split away. Failures of the form "expected Eq, only ⪯ holds" are the
signature of exactly this; resolve them by relaxing the inner claim, NEVER by
re-adding room hypotheses.

## 4. D2 — stabilization (mostly plumbing)

Feed `profileAt_hbounded` (✓ exists) + D1's `profileLEk_step` for all i ≥ N₁
into `profile_stabilizes` ⟹ ∃ i₀ ≥ N₁, ∀ i ≥ i₀, `profileEqk k (pᵢ) (pᵢ₊₁)`.
Get N₁ from `exists_domRank_k` ("after N₁ no domRank < k", i.e. (E1)). This
is thesis step 2.

## 5. D3 — mᵢ ≥ k eventually (thesis step 3), NEW but small

Assume mᵢ := kcutLast k (profileAt i) < k at some i > i₀; obtain a q_F-visit
after i: the accepting run visits an accepting state q_F i.o. (from
`haccept`-shaped acceptance of the Büchi run; an "i.o. visit" lemma may
already exist — check `red_ne_empty_io`-adjacent material.
If missing: prove `∃ q ∈ F, ∀ d, ∃ i ≥ d, ρ i = q ∧ ρ (i+1) ∈ F`-shaped
i.o.-visit lemma — pigeonhole over finitely many states).
At the visit transition (LEFT branch of (D1a)): the run state's new position
is a fresh child of its old position ⟹ its chain = old chain + 1 new bottom
element that is < k when (a-cases apply ⟹ green < k ⟹ contradict (ACT)),
otherwise the new k-cut ≠ old k-cut with old one =_k next one ⟹ contradict
D2's stability.  Conclude ∀ i > i₀, k ≤ kcutLast k (profileAt i).

Existing helpers to mine: `kcutLast_eq_mem`, `kcut_singleton`,
`rankProfile_strictly_increasing`, `rankProfile_last`, parent/chain
machinery in MacroState/Pipeline, the visit-branch facts inside
hmono_step (lines ≈1750–1800 area handle the same Δ-dichotomy).

## 6. D4 — discharge the soundness hypotheses in a new wrapper `soundness'`

    theorem soundness' (nba w haccept ms0 hinit htrans) : ∃ m, ... (as now)

  1. `exists_domRank_k` ⟹ k, (E1), (E2), and via `active_below_k_finite`
     the (ACT) used by the engine.
  2. D2, D3 ⟹ i₀ with stable cuts and mᵢ ≥ k.
  3. Room discharge for the engine (which stays as-is, only instantiated
     later): for i ≥ some N ≥ max(N₁, i₀):
     - arityᵢ ≥ k: from k ≤ mᵢ ∈ profileAt i ⊂ ranks-of-cᵢ and
       ranks-are-< arity (Fin-bound) — note mᵢ is a VALUE of the (i+1)-slice;
       check index alignment: mᵢ lives in tuple i; ranks of tuple i are <
       arityᵢ.
     - poolSizeᵢ ≥ k: poolSize ≥ arity (LC fresh ranks exceed poolSize and
       occupy [poolSize, poolSize+arity)); verify the exact relation from
       `macroStateSeq`/`Component` definitions; the two bounds in the
       signature were precision-crafted — recompute rather than assume.
     - hfrozenᵢ: arityᵢ ≥ k ⟹ all dense names 0..k−1 present in the slice ⟹
       # entries with .r < k ≥ k — legal BECAUSE we prove FROM
       post-normalize density, we do not assume it.
  4. k = 0 case (hk_pos): hk_pos is an ARTIFACT — the step-4 engine argument
     works verbatim for k = 0 (NO concrete-rank facts allowed anywhere, per
     §2/§2b; only forest decoding + bookkeeping). Do NOT special-case k = 0
     with a separate lemma; instead remove `hk_pos : 1 ≤ k` from `soundness`
     by repairing its k = 0 degeneracies. The case analysis:
     - "k overwritten by a smaller green rank" is vacuous (nothing < 0).
     - k = 0 red ⟹ the rank-0 entry is empty and sits in the LEADING
       all-empty zone of the pre-slice (its rank reaches `ranksAtEmpty` but
       not `img(α̃)` — the walk's pre-held zone). The run's successor
       occupies a nonempty entry, which therefore lies strictly RIGHT of the
       rank-0 slot; entry-index arithmetic (the rank-0 entry is the RC at
       2j₀+1, the run's entry is LC/RC at 2j* / 2j*+1) gives j* > j₀ (the
       j* = j₀ + run-in-LC(j₀) shape is excluded: LC(j₀) at 2j₀ < 2j₀+1
       would be a nonempty entry left of the rank-0 slot).
     - Forest decoding (det:494–516): every ancestor of j* lies strictly
       right of j* (parents are rightward), hence ≠ j₀; ranks injective ⟹
       the chain's root has rank ≠ 0. For k = 0 the k-cut of ANY profile is
       `[rp[0]]` (`takeWhile (· < 0) = []`), i.e. `kcutLast 0 p = p[0]` =
       the chain root's rank, so mᵢ ≠ 0, and step-3's mᵢ ≥ k gives mᵢ > 0.
     - Shift horn (det:1529–1535): names < k are immutable across the
       transition ((ACT): no rank < k is removed, and by (B2)-style counting
       in the SURVIVAL direction only — no density assumption); every
       surviving value > k receives a strictly smaller dense name
       (dense'(v) ≤ dense(v) − 1 because the removed k counted below v).
       The chain root has rank mᵢ > k ⟹ its name strictly drops ⟹ the
       k-cut changes value ⟹ contradicts D2's `profileEqk` stability.
     - Engine work: `hk_pos` feeds `hk0 : ¬k = 0` uses inside the engine
       (e.g. `kcutLast_eq_mem`'s k ≠ 0 side-condition — for k = 0 the
       dropWhile-nil branch is vacuous since every value ≥ 0, and the
       lemma's k = 0 instance holds via the cons branch; the hk0-omega
       branches re-derive). Grind these one at a time; each is small.
  5. k ≥ 1: feed everything into `soundness`.

## 7. Verification anchors while grinding D1

- The per-transition claims must hold for EVERY i (not just late i), so
  NOTHING in D1 may reference N₁/i₀/k-stability/ACT.
- Sanity-test each micro-lemma against BOTH regimes before assembling
  (H_ADD_TEST: mentally instantiate poolSize = 1, arity = 1, kᵢ = arity+1 —
  the chain must still ⪯-compare).
- If a tentatively-stated micro-lemma proves to need an assumption the
  thesis doesn't make, STOP and re-read det:1454–1496 — the corresponding
  thesis sentence is being mis-shaped (thesis has exactly the
  minA-vacuum + removal-monotonicity and nothing else).

## 8. After WP-D

WP-M (stated above), then WP-C packaging, then WP-E completeness, then WP-B
superseded/merged into WP-M. Update this PLAN when any of the D-items land;
delete or reword anything that drifts.

---

# ARCHIVE — historical development log below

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

**Naming convention (R6 complete):** the tree-model (correct) definitions
have the clean names (`normalize`, `preSliceToComponent`,
`msComponentTransition`, `macroTransition`, `macroStateSeq`,
`run_containment`, `profileAt`). All `_broken` defs/lemmas were deleted;
zero occurrences of `_broken` remain in the codebase.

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

### Current state (Sep 4 2026)

**Build:** green, 898 jobs, **0 errors, 2 sorries in 1 declaration**.

**WP-1 COMPLETE (Sep 4 2026, rounds 1–2): all three RC ≥k seams AND the LC
≥k seam closed — `hmono_step` is now FULLY PROVEN (4 → 2 sorries).**

Round 1 (commit a9294b2): RC ≥k parent Case B Regime (i).
- `RankTree.chain_descent_lt_split` STRENGTHENED: the first disjunct now also
  returns `∃ rest, rankProfile c j = rankProfile c child ++ rest` (child lies
  ON j's parent-chain) — pins the old k-cut boundary to `rank child`.
- Regime (i) assembly after the `(δ)` exclusion `hexcl`: `hexcl_c1`
  (c₁-side exclusion via normalize_dense_rank_ge_of_frozen + h_classify
  back-classification + h_inj + σ-monotonicity), both k-cut decompositions
  (`kcut_append_ge_cons`; old boundary = `rank child`), new-side
  `chain_split_head_le` with its HEAD BOUND, prefixes via
  `cross_component_profileLEk_chain` at t₀, and the **boundary crux
  b ≤ rank child** resolved by the RC(child)-slot witness (its own survivor
  when nonempty, else the Nat.find absorber via `prune_absorb_empty_rank_le`)
  fed to the head bound.

Round 2: LC ≥k seam — the whole RC ≥k block was LIFTED into a generalized
`have h_gek` in hmono_step's shared scope, stated for an ARBITRARY surviving
slot `u` whose step-entry sits at step-index `J ∈ [2p, 2p+1]`:
  `h_gek : ∀ u J, k ≤ rank p → u.val < pr.slice.length → u.val = σ(J) →
   J < ps.length → ps[J] nonempty → 2p ≤ J ≤ 2p+1 → pr[u].r ≤ rank p →
   k ≤ rank₁ u → profileLEk k (rp c₁ u) (rp c_i p)`.
Generalization deltas: σ-id and floor became hypotheses; `hB_win`'s window
weakened to `J < j` (odd case splits `j/2 = p` — trivial — vs `j/2 > p` —
parent_interval); the two `m = p` exclusion sub-cases ((δ) h_m_gt_p,
hexcl_c1's hp_lt_m) die by rank contra (rank m < k vs k ≤ rank p), since
σ(2p+1) = σ(J)+1 when J = 2p; the Nat.find absorber's `hfind_gt` uses
J/hJne.
- Right-child ≥k seam = `h_gek` at (u := RC(p) survivor, J := 2p+1).
- **Left-child ≥k seam**, by_cases on RC(p) = rightChild nba c_i p (w i):
  * **RC(p) nonempty**: adjacency u_rc = u_lc + 1 (the <k case's
    filter-count argument, rank-independent) + `profile_monotone c₁ k`
    (both slots carry Q_t sets) give `profileLEk k (rp c₁ u_lc) (rp c₁ u_rc)`;
    `h_gek` at u_rc + trans.  NO rank comparison between u_lc and u_rc —
    this kills the old "RC-rank ≥ LC-rank" open sub-case AND the
    `pr[u_lc].r = poolSize+p` no-absorption lemma requirement.
  * **RC(p) empty**: `prune_absorb_empty_rank_le ps 2p (2p+1)` (the window
    (2p, 2p+1) is empty, so the LC survivor absorbs the empty RC(p) entry of
    rank p) + set-injectivity give `pr[u_lc].r ≤ rank p`; `h_gek` applies to
    u_lc DIRECTLY at J = 2p.

**2 sorries in 1 declaration (`soundness` bridge):**

| # | Declaration | Sorries | What remains |
|---|---|---|---|
| 2 | `soundness` bridge | 2 | (a) k-never-red (~3358, det:1518–1532 Step 4): red + domRank=k → stability contradiction. (b) hgreen (~3403): green i.o. (C1 + left-child + hfrozen + stability, mirror of step3_4_combined Case A at i.o.). |

**Next work order:** WP-2 (k-never-red, ~300 lines, skeleton in §"1.
k-never-red" below) → WP-3 (hgreen, ~300 lines) → 0 sorries.

**Audit (Sep 5 2026, "any cheating?" check).**  Exactly 2 sorries (Soundness
3358/3403); no axiom / native_decide / unsafe / skipKernelTC / implemented_by
anywhere; prune, normalize, pruneWalk, profileEqk, kcutLast never modified
since root (only a Decidable-instance refactor + file split); the root's
vacuous `soundness : True` was replaced by the genuine parity conclusion.
CAVEATS (end-to-end work beyond the 2 sorries): `soundness` is conditional on
6 free hypotheses — `ms0`, `hinit`, `htrans`, `hdomrank_ge_k`, `hpool_ge_k`,
`hfrozen` — which are pipeline invariants NOT yet derived from the
construction (no invariant lemmas exist).  Full NBA-accepts ⟹ DPA-accepts
additionally needs: (a) initial macro state from `nba.start` (initialComponent
exists), (b) the invariants by induction along macroStateSeq, (c) a bridge
priority = DPA `prioSeq` (the priority is prune's emission inside
macroTransition, so this should be definitional).  Plan these as WP-4.

## WP-2 SYSTEMATIC MAP (Sep 5, post serious-attempt #1 — READ THIS BEFORE ANY WP-2 WORK)

### Current sorry shape
The hgreen_io sorry is ONE leaf: i ≥ i₀, hstable i, h_step3_4 i, k ≥ 1,
domRank = k, k ∉ green, k ∈ red, k < poolSize.  All sibling cases are
discharged inside the proof (k=0; A=∅ edge via the priority design fix;
k=poolSize via the death engine; green via priority_eq).

### Proven & committed (build green, sorry count 2)
Death engine `rankProfile_kcutLast_lt_of_rank_lt`; death lemma
`kcutLast_lt_of_survivor_rank_lt`; `imgAlphaHat_rank_of_entry`;
`step_rank_eq_of_set_eq`; `rank_k_step_entry_empty`; `List.minD_mem`;
`red_or_A_empty_of_domRank_eq`; `survivor_rank_eq_or_ge`;
`three_le_priority_of_green_red_empty`; A=∅ priority design fix (prune emits
2*(max step rank+1)+1 when A=∅, matching thesis det:426-428's |Q|+1 role).

### Established facts in the live leaf (all derived, most NOT yet formalized)
e* := the run state's step entry (∋ ρ(i+1), = LC(p) or RC(p), p = reducedSucc
position ≤ pos_i), σ := its survivor slot = pos_{i+1} (idxOf uniqueness).
(1) α̃(e*) > k  [ < k dies by the death lemma + h_step3_4 at i+1; = k dies by
    k ∈ red ].  (2) new-rank(σ) ≤ α̃(e*) − 1 (k missing from img(α̃),
    normalize_dense_rank_strictly_lt_of_missing).  (3) mᵢ = mᵢ₊₁ ≤ new-rank(σ)
    (hstable + kcutLast_eq_of_profileEqk + boundary ≤ last profile element).
    (4) All absorbed empties of any surviving entry have rank ≥ k
    (else green/red < k contra domRank = k) — via survivor_rank_eq_or_ge.
    (5) α̃(holder of an empty RC(j)) = rank j EXACTLY when the holder's own
    rank > rank j and the only ≤rank-j absorbed empty is RC(j) itself.

### THESIS AUDIT (Sep 5, late — det:1518–1532 vs our formalization)
The thesis's Step 4 chain, verbatim-structured: k red ⟹ the rank-k entry
marks an EMPTY set after step and is removed during prune ⟹ ("removed not
due to being overwritten") **all sets to the left in the tuple were empty**
⟹ the run state's set is strictly RIGHT of the rank-k position ⟹ **k cannot
be an ancestor node of that state, implying mᵢ > k** ⟹ "due to rank k being
removed, all sets with ranks > k (including the set with rank mᵢ) must get a
strictly smaller rank after merge and normalize" (the DENSE-RERANK DROP) ⟹
contradicts cut_k stability.  VERDICT PER STEP:
- Tree direction: CONFIRMED MATCHING — thesis det:495 defines parent as "the
  closest index to the RIGHT of i that has a smaller rank" — identical to our
  parent_right_of; children are left of parents (det:513).  So "k cannot be
  an ancestor of the run state's node" is POSITIONAL/TRIVIAL in BOTH
  constructions (ancestors sit strictly right of the node; the rank-k
  position j₀ < pos_i is left of the chain) — no set-nesting needed THERE,
  and **mᵢ > k (strictly!) is derivable in our setting**: the boundary = k
  would put the rank-k position j₀ on pos_i's rightward chain — impossible.
  (Our h_step3_4 only gave mᵢ ≥ k; the STRICT mᵢ > k is new and free.)
- The dense-rerank drop: ALREADY FORMALIZED —
  `normalize_dense_rank_strictly_lt_of_missing` (used for fact (2)).
  With all <k ranks surviving (else they'd be in R, contra domRank = k) and
  the rank-k entry removed, EVERY surviving rank > k strictly drops. ✓
- THE REMAINING GAP (= the wall, precisely): the thesis's final inference
  needs "the survivor of the old mᵢ-node lies on the run state's NEW chain"
  (so the new boundary ≤ the mᵢ-node's dropped new rank < mᵢ, contra
  stability).  In the thesis this rides on the tuple/tree construction's
  set-nesting discipline (the S^↓/subtree machinery, det:602–609: an
  ancestor's set contains the descendant's, so the mᵢ-set — ⊇ the run
  state's set — survives and stays an ancestor).  OUR rank-derived tree has
  NO set-nesting invariant along tree edges (verified: the parent of an
  LC-entry can be an RC-entry with an unrelated set), so THIS STEP DOES NOT
  TRANSFER.  This is a construction-design gap, NOT a Lean limitation, and
  NOT a misreading of the thesis — the thesis argument is sound FOR ITS
  construction; ours lacks the invariant it consumes.
- CONSEQUENCE for R-I: the absorber facts (survivor rank < k etc.) attack
  the same gap from the prune side; the (β) case (all-empty prefix) is where
  the missing nesting invariant would have been consumed.  R-E (port the
  nesting invariant: prove sets-parent ⊇ sets-child along our tree edges as
  an additional invariant of the construction — plausibly FALSE for LC/RC
  mixes; the honest alternative is to prove the NESTING-FREE substitute:
  the new chain's boundary node's entry's set intersects/contains the run
  image — i.e. recover just enough containment for the boundary step).

### THE WALL — FINAL FORM (Sep 5, session end: the greedy-descent reformulation)
Need: α̃(e*) ≤ mᵢ  (then mᵢ ≤ α̃(e*)−1 < α̃(e*) ≤ mᵢ — contra).
Since `normalize` is a dense ORDER-RESPECTING bijection (Pipeline:619-623),
dense(x) < dense(y) ⟺ orig(x) < orig(y), so the NEW chain of σ IS, by the
parent definition, a **greedy rightward rank-descent through the survivor
slice**: start at σ's slot; repeatedly jump to the NEAREST RIGHT survivor
slot with a smaller ORIGINAL (pruned) rank.  Consequences (all provable):
- Descent ranks strictly decrease; the new k-cut's boundary = the LAST
  visited node with rank ≥ k, with dense rank mᵢ (hstable); hence every
  visited ≥k node has pruned rank ≥ mᵢ, and the node after the boundary has
  pruned rank < k, hence **NO survivor strictly right of the boundary node
  has pruned rank in [k, mᵢ)** (else the greedy step would land in [k,mᵢ),
  contradicting "all visited ≥k ranks ≥ mᵢ" or "boundary is last ≥k").
- The old boundary node q_{j*} (rank mᵢ > k STRICTLY — audit gave this:
  j₀ < pos_i is left of pos_i's rightward chain) has its RC entry RIGHT of
  e*'s slot; if it survives, its pruned rank is in [k, mᵢ] (≤ mᵢ by
  absorption, ≥ k by prune_survivor_rank_ge with e₀.r = mᵢ ≥ k).
- KILL SHAPE: if q_{j*}'s RC-survivor has pruned rank < mᵢ, the greedy
  descent from σ either LANDS on it (→ a visited ≥k node with rank < mᵢ —
  CONTRADICTION with hstable) or is SHIELDED from it — i.e. some survivor
  with rank < (current descent rank) sits between the descent path and the
  q_{j*}-survivor; iterating, the shield must be a <k-rank survivor
  (survivors in [k, mᵢ) right of the boundary are excluded outright).
  ✅ PROVEN (committed, Pipeline.rank_lt_k_in_slice): all k ranks < k
  survive (RC-witness + red_iff converse + domRank_le_of_red) — so the
  survivors with pruned rank < k are EXACTLY k, and every pruned rank ≥ k
  has dense rank ≥ k.
  THE REFINED ENDGAME (counting form — final open step):
  - q_{j*}'s RC entry (rank mᵢ > k, right of e*'s slot): if it survives,
    its pruned rank ρ ∈ [k, mᵢ] (≥ k by prune_survivor_rank_ge, ≤ mᵢ by
    consolidation), so its DENSE rank ∈ [k, mᵢ]  — precisely:
    dense(ρ) = k + #{survivors with pruned rank in [k, ρ)}.
  - Old component: exactly mᵢ old positions have old rank < mᵢ (bijection);
    exactly mᵢ − k old positions have old rank in [k, mᵢ), each contributing
    an RC entry with that rank to the step.
  - hstable + the descent: the boundary node (last ≥k visited, dense rank
    mᵢ EXACTLY) sits at some position b; the node after it is < k; every
    visited ≥k node has dense rank ≥ mᵢ; NO visited node has dense rank in
    [k, mᵢ).  So if the descent would land on ANY survivor with dense rank
    in [k, mᵢ) — in particular q_{j*}'s RC-survivor when its pruned rank
    < mᵢ, or any old-rank-in-[k,mᵢ) survivor with a dropped pruned rank —
    we get the contradiction.  The ONLY escape: every such survivor is
    shielded by a <k survivor sitting between the descent path and it.
  ✅ ASSETS BANKED (committed this session): (i) `Pipeline.rank_lt_k_in_slice`
  — all k component ranks below k SURVIVE (RC-witness + red_iff converse +
  domRank_le_of_red); (ii) `nonempty_of_rank_lt_domRank` (pre-existing) —
  empty step entries never carry ranks < k, so <k survivors have NONEMPTY
  original entries and UNCHANGED ranks (fact 4 complete); (iii)
  `Pipeline.normalize_rank_surjective` — the dense rerank is surjective
  onto [0, length); with poolSize = arity (macroTransition: poolSize :=
  slice.length = arity, a definitional construction property — see
  macroTransition at Hpsi.lean:55 and preSliceToComponent's
  `Component Q ps.length`), every transition component's rank is a
  BIJECTION onto [0, arity).  The old-side premise of the counting kill is
  therefore CLOSED: exactly mᵢ − k old positions carry old ranks in
  [k, mᵢ) (surjectivity + injectivity), each contributing an RC step entry
  with that exact rank.
  ✅ DONE (committed): `Pipeline.normalize_dense_rank_eq_of_lt_k` — the
  dense rerank is the IDENTITY on the <k block (hfrozen + all values <k
  present as hypotheses; both toFinset counting bounds + the b=0 tie
  argument from normalize_dense_rank_le's internal proof).  Consequence:
  every pruned slot with pruned rank r < k keeps dense rank r, i.e. the
  NEW component's <k ranks are IDENTICAL to the pruned ones — and (by
  rank_lt_k_in_slice + normalize's surjectivity onto [0,length)) the new
  <k positions are in ψ-correspondence with the old ones.
  ✅ ENGINE DONE (committed): `Pipeline.normalize_dense_rank_eq_count` —
  dense rank of slot i = #{j : pruned[j].r < pruned[i].r} exactly (the
  #smaller term of normalize's definition; tie term 0 by distinctness).
  NOTE (design finding): the drop lemma's `h_lt` premise (pruned rank <
  slice length) is NOT true for the pruned slice in general — the drop
  must go through the COUNT identity, not the h_lt-based drop lemma: the
  m_i-survivor's dense rank = #{pruned < its pruned rank} = k (the <k
  block: exactly k values via h_val) + #{pruned in [k, rho)} — and the old
  count below m_i was m_i (bijection) — the balance is the forcing.
  ✅ ENGINE DONE (committed): `Soundness.psi_survivor_rank_exact` — every
  old <k position's RC entry survives with pruned rank EXACTLY its old
  rank (≤-witness + dichotomy upgrade).  Combined with
  normalize_dense_rank_eq_of_lt_k: the <k survivors keep BOTH their pruned
  and their dense ranks — the ψ-chain identification is now fully formal
  ground.
  ASSEMBLY STATE (this session, after the RC-case constraint):
  - The interval claim is PROVEN-GRADE: every survivor slot strictly
    between σ's slot and ψ(q_{j*-1})'s slot has dense rank ≥ mᵢ (the
    chain segments each forbid ranks < the child's rank ≥ mᵢ; the
    <k identification ψ(q_v) = the chain's rank-r_v nodes is now FULLY
    ENGINE-BACKED: hstable's kcut equality + ψ-exactness + the dense
    identity on <k + normalize_rank_injective).
  - THE NEXT LEAF-HAVE (route found, not yet formalized): h_gt ⟹
    k ∉ e*'s trailing — else `pruneWalk_held_survives_rank_le_trailing`
    (Pipeline:1602, applied with h := e*, r₀ := k) yields a survivor of
    e*'s set with pruned rank ≤ k, contradicting h_gt (> k).  The walk
    -state decomposition at e_k's slot then gives: (i) e_k's slot < e*'s
    slot ⟹ j₀ < p ≤ pos_i (THE POSITIONAL FACT), or (ii) a nonempty
    entry A sits strictly between e*'s and e_k's slots (then A's survivor
    is a <k survivor right of σ when A = RC(u), rank u < k — feed into
    the chain-membership analysis), or (iii) the all-empty-prefix
    discard case (e_k's rank silently dropped — then the <k count
    #{pruned < k} = k via hfrozen still pins the <k block, and j₀'s
    position is unconstrained — the residual open sub-case).
  - The count balance NEVER contradicts alone (drops compensate gones
    exactly) — the descent/parent structure (nearest-right-smaller) is
    ESSENTIAL; the interval claim above is its formal core.
  ✅ IN-LEAF (committed): the RC-case rank constraint — e* = RC(p) →
  rank p > k (< k: ψ-exact survivor + h_gt; = k: p = j₀ by rank-injectivity
  + e_k empty contra the run-state witness).  This is the first piece of
  the positional structure of the live case.
  - REMAINING for the kernel (in order): (1) ✅ DONE (committed):
  `Soundness.macroStateSeq_rank_surjective` — every value v < arity is
  achieved by c_i's rank (i ≥ 1 via macroStateSeq_succ + the pruned-slice
  distinctness bridge + normalize_rank_surjective + macroTransition_rank_eq_r;
  i = 0 via the ms0 hypotheses hsurj0/h_inj0).  In the live leaf (i ≥ i₀ ≥ 1):
  every v < k ≤ arity is an old rank → rank_lt_k_in_slice gives its RC entry
  surviving with pruned rank v → h_val for normalize_dense_rank_eq_of_lt_k.
  (2) hstable's <k cut elements are the same VALUES in old and new (they
  are, both = [0..j*-1]-subsequence of ranks < k... actually directly:
  profileEqk gives kcut equality; the old <k cut part = the old chain's
  ranks < k = a subsequence of distinct values < k; new likewise; equal
  lists!); (3) the boundary: old boundary mᵢ > k STRICT (audit's free
  fact, positional), its RC entry's survivor (if survives) has pruned rank
  in [k, mᵢ] and dense ≤ pruned; if pruned = mᵢ, dense = mᵢ (a ≤ mᵢ via
  values-below-mᵢ count + ≥ via... the mᵢ-value count needs values [k,mᵢ)
  present — NOT automatic — this is where the forcing lives: if some value
  in [k,mᵢ) is missing from the pruned slice (e.g. k itself, red!), the
  dense rank of the mᵢ-entry is < mᵢ — the DROP — and hstable says the new
  chain's boundary is mᵢ EXACTLY, so the new boundary's entry is NOT the
  old mᵢ-entry's survivor → it is a dropped-in absorber or an entry with
  pruned rank > mᵢ → descend/land analysis as mapped below.
  Then: boundary dense rank mᵢ (hstable) ⟺ exactly mᵢ survivors below it;
  the old count says mᵢ − k + 1 of the [k, mᵢ] RC entries existed
  (mᵢ − k with ranks in [k, mᵢ) + the rank-k one); rank-k is RED (gone);
  pruned ranks of survivors ≤ original (consolidation drops only); so
  #{survivors with pruned < mᵢ} ≤ k + (mᵢ − k − 1) + #{absorber drops
  into [k, mᵢ)} = mᵢ − 1 + #absorbers — forcing ≥ 1 absorber drop into
  [k, mᵢ) — the compensating early-α̃-drop EXISTS; combine with the
  descent-landing analysis for the final contradiction.
  - THE COUNTING KILL (to formalize): the boundary has dense rank mᵢ
    ⟺ exactly mᵢ survivors have pruned rank < its pruned rank.  The old
    rank-mᵢ level: mᵢ old entries (RC of the mᵢ positions with rank < mᵢ)
    + LC entries (all ≥ poolSize ≥ mᵢ).  Since the rank-k RC entry is GONE
    (red), at most mᵢ − 1 of the old below-mᵢ RCs survive-as-RC; but
    consolidation can only DROP pruned ranks below their originals, so
    #{survivors with pruned rank < mᵢ} ≤ mᵢ − 1 + (drops from above mᵢ).
    The drops-from-above are the absorbers of empty RCs — each absorber's
    pruned rank = min(own, absorbed ranks) — and absorbed ranks ≥ k (fact 4,
    survivor_rank_eq_or_ge).  So the count #{pruned < mᵢ} = k + #{pruned in
    [k, mᵢ)} where the [k, mᵢ) survivors are: surviving old-[k,mᵢ) RCs
    (≤ mᵢ − 1 − k of them since rank-k is gone... minus more gone) PLUS
    dropped-from-above absorbers.  The dense rank mᵢ boundary forces
    #{pruned in [k, mᵢ)} = mᵢ − k EXACTLY — i.e., NOT ONE of the old
    [k, mᵢ) RC entries is missing or dropped, AND no absorber dropped into
    [k, mᵢ).  But the rank-k entry IS gone — rank k is one of the old
    [k, mᵢ) ranks — CONTRADICTION unless an absorber dropped INTO [k, mᵢ)
    to compensate — and that absorber has pruned rank in [k, mᵢ), dense rank
    in [k, mᵢ), and is landed-on-or-shielded...  This closes the loop:
    the compensating absorber is exactly the early-α̃-drop, and the descent
    must land on it (contradiction) or it must be shielded — iterate the
    shield analysis on IT: its shield must again be < k (survivors in
    [k, mᵢ) are excluded) — a SECOND <k survivor strictly between the
    first absorber and the descent...  The descent has σ's position on the
    left; the shields accumulate; the final formalization target is the
    termination/position bookkeeping of this iteration.
  (Previous wall text superseded — it reduced to the same connection:)
  Every route tried reduces to: **connect the old k-cut boundary node q_t
  (ancestor-or-self of pos_i with rank mᵢ) to a node of the NEW chain from σ**.
The blocker in all variants: the new chain from σ(RC(j)) steps to "the nearest
right survivor with α̃ < α̃(RC(j))", and α̃ can DROP EARLY — an entry can
absorb far-right empties with ranks below the next ancestor's rank (e.g. the
rank-0 root position's RC entry, if empty and in the absorbed run) — so the
"fate descent" along the ancestor chain can JUMP PAST fate-carriers.  The
thesis (det:1528-1532) bridges this implicitly via its lower-set/subtree
machinery (S^↓, ←(i), det:602-609); our tree is rank-derived and carries no
set-nesting invariant along tree edges, so the thesis argument does NOT
transfer directly.

### Routes explored (verdicts — do NOT retry without a new idea)
- R-A "boundary-node survivor ancestry" (route (a)): BLOCKED at the same wall
  (needs σ(RC(q_t)) on the new chain; early-α̃-drops break it).
- R-B "naive rp_idx descent" (route (b), 1st pass): DEAD — profileLT on full
  profiles does not descend strictly to k-cuts ([1,7,2] ≺ [1,7,9] share cut
  [1,7]); equality case gives no contradiction.
- R-C "equality-refinement" (serious attempt #1, this session): PARTIAL —
  yields a real structural lemma: **p < pos_i ⟹ cut(rp c_i p) = cut(π_i)**
  (hmono+hstable give cut(π_i) ≼ cut(rp p); rp_idx + the monotonicity fact
  below give cut(rp p) ≼ cut(π_i); asymmetry kills strictness on either
  side).  Corollary: by rank injectivity, p's and pos_i's chains share the
  SAME boundary node q* (the unique rank-mᵢ node) and the same <k ancestor
  ranks.  STILL lands on the wall: q*'s survivor must be connected to the new
  chain from σ.  The monotonicity half-lemma IS provable and is an asset:
  **profileLT a b ⟹ profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b**
  (case check: lex divergence at t always descends to cut divergence at t —
  all three <k/≥k sub-cases; prefix+longer case gives equality when b's
  boundary exists, strict-else).  NOT YET PROVEN IN LEAN (~100 lines,
  self-contained ProfileTheory — recommended first concrete task).
- R-D "fate descent / ancestry" (2nd pass): the descent claim
  "the new chain from σ(RC(p)) visits the fate-carrier of every ancestor
  rank ≥ k" is FALSE in general — early α̃ drops make the chain jump past
  fate-carriers (verified by the α̃(RC(q_v)) ∈ [k, rank q_v] analysis: the
  chain stops at the first fate-carrier whose α̃ < the next ancestor's rank).

### Candidate routes NOT yet exhausted
- R-E **Subtree/containment route (thesis-faithful):** port the thesis's
  S^↓ machinery: prove ρ(i+1)'s position lies in the subtree of the survivor
  of q_t (or of q*'s fate-carrier) via SET containment of subtree unions
  (MacroState.lean already defines `subtree`/`leftBound`; no lemmas connect
  them to the transition).  Risk: needs a containment invariant
  ( setImage(sets j) ⊆ setImage(subtree(q)) for j in q's subtree ) — plausibly
  provable from disjointness + the leftmost-reaching (reducedSucc) structure;
  NOT yet attempted.  This is the most thesis-faithful remaining route.
- R-F **New-boundary identification:** prove directly that the new chain's
  boundary slot s_u (new-rank = mᵢ, α̃(s_u) > mᵢ) has its entry positioned
  strictly LEFT of the rank-mᵢ entry's position q_t — then the <k prefix
  equality (hstable, elementwise) + injectivity force the OLD chain above q_t
  to have the same node multiset as the NEW chain above s_u — and derive a
  length/counting contradiction (the old chain above q_t contains the rank-k
  node j₀ iff... ).  Speculative; needs a concrete counting statement.
- R-G **Strengthen hmono to an equality criterion:** prove: under hstable +
  k-red, p = pos_i FORCED (using R-C's shared-boundary corollary + the
  positional fact pos_i > j₀ + RC(j₀) empty + reducedSucc leftmost: if p < pos_i
  the shared boundary node q* is a common ancestor ≥ ... — derive that q*'s
  entry RC(q*) is EMPTY-or-absorbed and contradict the cut equality via the
  death lemma applied at q*'s survivor).  Most promising SHORT route if the
  q*-survivor analysis closes; reuses R-C's corollary.
- R-H **Weaken the goal honestly:** if the wall persists, consider proving
  k-never-red only for the priorities that matter for soundness (the min-i.o.
  priority) — likely NOT weaker enough to help; keep as last resort.

### Recommended order — PROGRESS (Sep 5, late)
1. ✅ DONE & COMMITTED: the kcut-monotonicity block (~330 lines, sorry-free):
   `kcut_mono_of_profileLT` + helpers (cons passthrough/stop, cons-lift,
   head-divergence, drop-form divergence extraction, prefix descent).
2. ✅✅ DONE — α̃(e*) > k IS NOW PROVEN (committed): in-leaf `h_ne_k`
   (a survivor of e*'s set with rank k would put k in the pruned-rank image,
   contra red_iff's second component) and `h_gt` (α̃ < k dies via
   kcutLast_lt_of_survivor_rank_lt — the pos_{i+1} = ⟨n⟩ transport uses the
   simp-only unfolding chain [macroStateSeq, macroTransition,
   msComponentTransition, preSliceToComponent_normalize, preSliceToComponent,
   List.get_eq_getElem, Fin.val_mk] and EXPLICIT normalize_get_s args with hn
   to avoid the rw bound-mvar leak; the hpsiComponent-form must be stated
   verbatim in h_at_i1 so omega sees identical atoms).  THE SORRY AT
   Soundness.lean:3812 IS NOW EXACTLY THE LIVE-CASE KERNEL: given e* (the
   run state's LC(p)/RC(p) entry, nonempty, surviving with α̃(e*) > k) and
   e_k = RC(j₀) empty with rank k, derive the contradiction — i.e. the R-G
   attack (kcut_mono_of_profileLT + rp_idx + the shared-boundary q*) or R-E.
   The prior text of item 2 (superseded) read: ✅ MOSTLY DONE in-proof inside the leaf: (a) e_k exhibit + EMPTY
   (red_iff + imgAlphaHat_rank_of_entry + step_rank_lt_poolSize_
   is_rightChild + rank_k_step_entry_empty; k < poolSize from hpool_ge_k +
   k ≠ poolSize); (b) the run state's entry e* via the NEW standalone lemma
   `Soundness.run_succ_in_step_entry` (pos_i via idxOf-unique, p ≤ pos_i via
   leftUnion, ρ(i+1) ∈ LC(p) ∪ RC(p)) + the LC(p)/RC(p) step-entry
   construction (step_getElem?_leftChild/rightChild + mem_iff_getElem?,
   nonempty via the ρ(i+1) witness).  REMAINS in-proof (~50 lines,
   mechanical): the survivor slot σ of e* (nonempty_entry_survives_prune),
   pos_{i+1} = σ (idxOf-unique at i+1 + prune_slice_pairwise_disjoint +
   normalize_get_s), then α̃(e*) > k: α̃ < k dies via
   kcutLast_lt_of_survivor_rank_lt (the transition component is
   hpsiComponent, definitional) contra h_step3_4 at i+1; α̃ = k dies via
   k ∈ slice.map(·.r) contra red_iff's second component (h_hat_not).
3. ⏳ NEXT: R-I (**NEW route found Sep 5 late — the absorber argument**;
   concretizes R-G's missing step).  Setup: e_k = RC(j₀) empty rank k,
   j₀ < pos_i; let e' := the FIRST nonempty step entry after position j₀
   (exists: pos_i's entry is nonempty, so e' ≤ pos_i positionally).  Facts
   derivable from the pruneWalk semantics (pruneWalk: a nonempty entry emits
   the held entry with rank min(held.r :: trailing); empties accumulate into
   trailing): (i) e' is the ABSORBER of k — its survivor's pruned rank
   r_a = min(e'.r, ranks of empties in (j₀, e')) ≤ k, and r_a ≠ k since
   k ∉ img(α̃) — so **r_a < k**; (ii) by fact (4) (absorbed empties have
   rank ≥ k, via survivor_rank_eq_or_ge + domRank = k) the trailing ranks are
   ≥ k, forcing **e'.r = r_a < k** (the absorber's own rank is < k, unchanged).
   ✅ UPDATE (same session): the absorber-inversion lemma ALREADY EXISTS —
   `Pipeline.pruneWalk_held_survives_rank_le_trailing` (:1602): from a walk
   state holding h (h.s nonempty) with r₀ ∈ trailing, some survivor of h's
   set has pruned rank ≤ r₀.  So case (a) — a nonempty step entry precedes
   RC(j₀) — gives a survivor with rank ≤ k, hence < k (k ∉ img(α̃)).  TWO
   remaining gaps: (α) the walk-state inversion "if some entry before RC(j₀)
   is nonempty then held ≠ none at RC(j₀) with k ∈ trailing" (~40 lines,
   pruneWalk induction on the prefix); (β) case (b) — ALL entries before
   RC(j₀) empty (the pre-first-nonempty prefix): the k joins a trailing with
   held = none and is DISCARDED at the first nonempty (the walk resets
   trailing) — here the contradiction must come from elsewhere: the
   LC-monotonicity (leftUnion grows with j ⟹ LC(j₀) empty ∧ ρ(i+1) ∈ LC(p)
   nonempty ⟹ p > j₀) and the old-chain <k nodes (positions > pos_i > j₀)
   surviving with UNCHANGED ranks r₀..r_{j*-1} — the dense-rank-0 root
   identification is the natural next probe.
   THEN the endgame (unchanged from the wall): connect e'/σ_a to the new
   chain of σ — e' ≤ pos_i + rp_idx + kcut_mono give cut(rp e') ≼ cut(π_i);
   the new chain's <k part must contain e''s dense rank — the contradiction
   shape is mᵢ ≤ α̃(e*)−1 < α̃(e*) vs α̃(e*) ≤ mᵢ.  If the connection still
   blocks, R-E (thesis subtree containment, det:602–609) is the fallback.
   (Prior item 3 text — superseded: R-G with kcut_mono_of_profileLT + rp_idx
   + hmono + hstable ⟹ p < pos_i ⟹ cut(rp c_i p) = cut(π_i) ⟹ shared
   boundary q*; the q*-survivor step is exactly what R-I now attacks via the
   absorber instead.)
4. WP-3 (hgreen): assess independence from the wall before starting.

**Next work order (updated Sep 1 2026, post RC-root closure; 4 sorries left):**

**Recommended order of attack — three self-contained work packages:**

**WP-1 (do first): the ANC-extension lemma `hpsi_parent_ge`.**
Statement: fix `c`, `x`, slices as in Hpsi.lean, `rank p ≥ k ≤ domRank`, and
`u` = the surviving RC slot of `p` (with `rank_u ≤ rank p`, `rank_u ≥ k`).
Define the mixed map `ψ' j := if rank j < k then ψ j else u` (ψ' agrees with
the local ψ on `<k` positions and maps `p` itself to `u`). Prove:
1. `ψ'`-parent preservation for `<k` positions whose parent is ALSO `<k`
   (immediate from `h_ψ_parent` — the local ψ and ψ' agree there);
2. `parent(u) = ψ'(parent p)` when `rank p ≥ k` and `c.parent p = some q` with
   `rank q < k` — the single genuinely new fact (nearest-with-smaller-rank
   through prune+normalize at the boundary);
3. `ψ' p = u` (definitionally true by construction, unlike the fallback-ψ).
Then `cross_component_profileLEk_chain` with `ψ'` gives
`profileLEk k (rp c₁ u) (rp c p)` — discharging ALL THREE ≥k seam sorries at
once (LC-≥k included, via the same map with `u := u_rc` when RC survives).
Root sub-case (`p` a `≥k` root): old cut = `[rank p]`, new boundary ≤ rank p
and every element of `rp c₁ u` ≤ `rank_u` ≤ rank p (suffix-bound) — direct
singleton argument. Estimated ~200–300 lines, unlocks 3 sorries.

**WP-1 refinement (Aug 31 2026, after first proof attempt):**

WP-1's boundary fact `parent(u) = ψ q_top` (q_top = topmost `<k` ancestor of
p) does NOT follow from order-preservation alone: ψ q_top lies LEFT of u
with smaller rank, but parents are to the RIGHT. The missing argument is the
**no-intervening-parents** claim (PLAN's Aug 24 note, now the crux): between
consecutive chain images `ψ q` and `ψ q'` (q the parent of q'), no slot in
between has smaller rank than `ψ q`'s target — i.e. `parent (ψ q') = ψ q`.
This is a position-tracking argument over the pruned slice (~150 lines),
dischargeable from `prune_slice_s_order` (order preservation) +
`prune_slice_set_injective` + the ascending-profile bounds. Once proven,
the snoc assembly completes WP-1.

**WP-1 progress (Sep 1 2026): RC ≥k ROOT seam CLOSED (5 → 4 sorries).**

New machinery (all proven, build-verified, commit b626581):
- `ProfileTheory`: `kcut_head` (kcut preserves the head of a nonempty list),
  `kcut_ne_nil_of_ne_nil`, `pairwise_lt_le_getLast` (sorted list: elements
  ≤ last), `profileLT_cons_singleton` (profileLT (a :: t) [b] for a < b).
- `Hpsi.prune_survivor_rank_ge`: a step entry with nonempty set and rank ≥ k
  surviving prune at slot m has NORMALIZED rank ≥ k. Proof: surviving rank =
  original (≥ k) or consolidated ≠ original → `ranksAtEmpty` → green →
  `≥ domRank ≥ k` (domRank_le_of_green), then
  `normalize_dense_rank_ge_of_frozen` (hfrozen) lifts to the dense rank.
  This is the reusable "survivor floor" — the LC seam's inline copy of the
  same argument (h_lc_rank_ge_k + hu_lc_ns_r_ge_k) can later be replaced by
  a call to it.
- Soundness: RC ≥k root sub-case proven: rp c_i p = [rank p] (kcut = [rank p]
  by kcut_singleton); every element of rp c₁ u is ≤ c₁.rank u (floor +
  pairwise_lt_le_getLast) ≤ rank p; kcut(rp c₁ u) is nonempty with head
  a_head ≤ rank p; if a_head < k ≤ rank p → profileLT_cons_singleton;
  if a_head ≥ k → kcut = [a_head] and singleton comparison (≤ or =).

**WP-1 remaining architecture (Sep 1 2026, second analysis round):**

The mixed-map ψ' chain-lemma route is DEAD (P-closure fails for ≥k parents;
the fallback-ψ breaks h_parent). The correct decomposition, per sub-case:

*RC ≥k parent sub-case (rank p ≥ k, c.parent p = some q):*
- **Case A (rank q < k)** — boundary-parent fact `c₁.parent u = ψ q` holds.
  Three conditions via `parent_eq_some`:
  (i) u_raw < ψ q: position order of the two RC survivors (step 2p+1 < 2q+1);
      NOTE `rc_pos_monotone` needs rank < k — use `prune_slice_s_order`
      directly (it takes nonemptiness, which we have for both).
  (ii) c₁.rank (ψ q) = rank q < k ≤ c₁.rank u: hpsi_r_exact + survivor floor.
  (iii) minimality: every pr-slot m ∈ (u_raw, ψ q) has pr[m].r ≥ pr[u_raw].r.
        PROOF SKETCH (verified by hand): survivors with step idx in
        (2p+1, 2q+1) are RC(r)/LC(r), r ∈ (p, q], plus LC(q).
        - RC(r): own rank ≥ rank p (parent_interval c (hp: p<r<q)); if
          consolidated, it absorbed only empties in (2r+1, ≤2q+1) — RC(r″)
          with r″ ∈ (r, q): rank r″ ≥ rank p (parent_interval) ⟹ floor ≥
          rank p.
        - LC(r): own rank poolSize + r > rank p; trailing empties = RC(r″)
          ranks ≥ rank p (as above) and LC(r‴) fresh ranks > rank p ⟹ floor
          ≥ rank p. Crucially RC(q) is NONEMPTY (rank q < k ≤ domRank), so
          the next nonempty after any t ∈ (2p+1, 2q+1) is ≤ 2q+1 — the
          trailing window stays inside (2p+1, 2q+1). ✓
        MISSING LEMMA (the only new pruneWalk work, ~100–150 lines):
        **range-restricted consolidation floor** — "the entry emitted for a
        held entry h (at step idx t) has rank ≥ B, provided B ≤ h.r and every
        empty entry in ps with step idx ∈ (t, idx of next nonempty) has rank
        ≥ B". `consolidated_lt_original_in_ranksAtEmpty` is too coarse
        (ranksAtEmpty is global); the range restriction needs a pruneWalk
        induction tracking the current position. Once (iii) is available:
        minimality via `normalize_rank_le_iff` (order iso), then
        `parent_eq_some` gives c₁.parent u = ψ q, `rankProfile_cons_parent`
        + the <k-chain PROFILE EQUALITY rp c₁ (ψ q) = rp c_i q (chain lemma
        with P := <k + hpsi_r_exact pointwise equality — needs h_ψ_parent
        EXTRACTED from hmono_step into Hpsi.lean, ~100 lines) + kcut of an
        all-<k append (rp c_i q all <k, boundary = appended rank) +
        `profileLT_append_last`/equality with c₁.rank u ≤ rank p. Case A
        total ≈ 250–300 lines.
- **Case B (rank q ≥ k)**: kcut(rp c_i p) = kcut(rp c_i q) (rp c_i q contains
  the ≥k element rank q — needs `kcut_append_ge_of_mem_ge : (∃ x ∈ B, k ≤ x)
  → kcut k (B ++ [r]) = kcut k B`, ~15 lines, NOT yet written). Then need
  profileLEk k (rp c₁ u) (rp c_i q). Key structural facts (hand-verified):
  (a) c₁.rank u ≥ k (survivor floor ✓ proven);
  (b) u cannot be a <k slot: if it were, classification (h_classify) makes
      u = ψ m with RC(m)'s set = RC(p)'s set ⟹ m = p (step-set injectivity)
      ⟹ rank p < k, contradiction;
  (c) INTERCEPTION: every pr-slot z > u_raw with ns[z].r < ns[u_raw].r lies
      ON u's parent₁-chain (the chain's next hop is the NEAREST such slot,
      so it cannot skip over z); hence the chain terminates at a root s_J
      with rank s_J ≤ ns[z].r for every such z;
  (d) if some <k position m > p exists, ψ m intercepts ⟹ rank s_J < k,
      contradicting (a)+(b)-style chain analysis ⟹ in the all-≥k-chain
      sub-case, no <k position lies right of p;
  (e) OPEN END (the genuinely hard remainder): bounding the chain root's
      rank by rank q / rank a₀ (p's tree root) when RC(a₀) is empty — the
      interception bound needs SOME right-of-u_raw slot with ns-rank ≤ the
      target. If RC(q) is nonempty with pr-rank < pr[u_raw].r, the
      boundary-parent argument (ii)+(iii) with q in place of the <k parent
      gives c₁.parent u = RC(q)'s slot and the recursion continues on q
      (rank q < rank p — strong induction on rank). Sub-case A' (rank q < k)
      is Case A; sub-case B' (rank q ≥ k, RC(q) nonempty, pr-rank ordered)
      recurses; the truly stuck corner is RC(q) empty or pr-rank ≥ pr[u_raw].r.
- **LC ≥k seam**: in the RC(p)-nonempty + pr[u_rc].r < pr[u_lc].r sub-case,
  adjacency (u_rc = u_lc + 1 — needs only LC(p) nonempty for the count) +
  `parent_eq_some` give parent₁(u_lc) = u_rc, and `profileLEk_append_ge`
  (rank u_lc ≥ k ✓ already in context) reduces LC ≥k to the RC ≥k result.
  Other sub-cases (RC(p) empty, or RC-rank ≥ LC-rank) open.

**Boundary crux analysis (round 7) — the last open fact for Case B.**

After both chain_splits, the goal reduces (equal-prefix case) to:
  head tail₁ ≤ head tail₂, i.e. ns(X_m) ≤ rank child, where
  - X_m = the chain-node on u's chain whose parent₁ is ψ t₀ (head tail₁'s
    origin; ns(X_m) ≥ k from the tail's ≥k property),
  - child = t₀'s chain-child (parent_i child = some t₀, rank child ≥ k,
    head tail₂'s origin).

Worked examples (hand-verified, both regimes): crux holds with equality or
strictly. Emerging structure: in both examples X_m = the RC(child)-slot,
and then ns(X_m) = dense(α̃(RC(child))) ≤ dense(rank child) ≤ rank child
(dense monotone in α̃; #{pr < v} ≤ v by distinctness). So a sufficient
route: show the last ≥k interception on u's chain before ψ t₀ is exactly
the RC(child)-slot — plausible since both have parent₁ = ψ t₀-candidates
and the RC(child)-slot's pr-rank = rank child < rank-of-everything between
child and t₀ — but NOT yet proven.

Crux resolution sketch (round 8, one corner open): let s = the survivor
slot of the RC(child) entry WHEN RC(child) ≠ ∅ (its ns ≤ rank child via
nonempty_entry_survives_prune_rank_le + dense monotonicity).
- s = X_m: done. s > X_m: X_m's parent₁-minimality (s ∈ (X_m, ψ t₀)) gives
  ns(X_m) ≤ ns(s) ≤ rank child. s < X_m on the chain: chain ns-ranks
  strictly decrease ⟹ ns(X_m) < ns(s) ≤ rank child. s < X_m off the chain:
  s lies strictly between consecutive chain-nodes y_i < s < y_{i+1}, failed
  to qualify for y_i ⟹ ns(y_i) ≤ ns(s), and the later chain-nodes (incl.
  X_m) have ns < ns(y_i) ≤ ns(s) ≤ rank child.
- OPEN CORNER: RC(child) = ∅ (rank child ≥ k is not dominating-protected).
  Then no s exists; need a replacement witness or a direct argument for
  ns(X_m) ≤ rank child. NOTE: if RC(child) = ∅ and every slot in
  (X_m, ψ t₀) has pr ≥ α̃(X_m) ≥ k, the old tail₂'s head (= rank child)
  vs the new head must be compared without s.

✓ LANDED rankProfile_length_map (9f6a58f).

Crux route refined (round 9) — replace the on/off-chain case analysis with
a STRENGTHENED chain split: `chain_split_head_le` (RankTree, ~80 lines, same
induction skeleton as chain_split_of_bounded_candidate, hypothesis z < w):
  ∃ b tail, rp c z = rp c w ++ (b :: tail) ∧ K ≤ b ∧ (∀ x ∈ b::tail, K ≤ x)
  ∧ (∀ z', z ≤ z' < w → K ≤ rank z' → b ≤ rank z')
  (the head b is ≤ EVERY ≥K slot in [z, w)).
  Induction: y = parent z ≤ w; y = w ⟹ b = rank z and the slots in (z, w)
  don't qualify for z (parent_interval) ⟹ rank z ≤ rank z'; y < w ⟹ b = b_y
  and z' = z via b_y ≤ rank y < rank z (IH at y + parent_rank_lt), z' ∈ (z, y)
  via rank z ≤ rank z' < ... wait: b_y ≤ rank y (IH at y) and rank y < rank z
  ≤ rank z' (parent_interval at z), z' ∈ [y, w) via IH.
  Then the crux: the witness z* = the surviving slot whose consolidation
  interval contains step 2·child+1 (the RC(child)-slot itself if RC(child)
  ≠ ∅, else the nearest survivor to its left — exists ALWAYS):
  ns(z*) ≥ k free from hexcl_new + h_rank_u_ge; b ≤ ns(z*) by the head-bound;
  ns(z*) ≤ rank child needs the NEW Pipeline fact: the surviving entry's
  α̃ ≤ the rank of any empty entry it absorbs (α̃ = min over the interval;
  ~50 lines pruneWalk induction) — this ALSO covers the RC(child) = ∅ corner
  uniformly. Then b ≤ ns(z*) ≤ dense(rank child) ≤ rank child.

**Regime (ii) reduction (Sep 3 2026) — Case B, parent_p chain all >= k.**

Old cut is a SINGLETON: rp c_i parent_p all >= k and rank p >= k
  =>  kcut k (rp c_i parent_p ++ [rank p]) = [r0],
  r0 = first element of rp c_i parent_p = chain-root rank of parent_p
  (chain root = suffix-min position: parent i = none iff rank i = min over j >= i).
New cut's FIRST element is always rho_u = first element of rp c1 u
  (= chain-root rank of u in c1):
  - rho_u < k: new cut = (<k prefix) ++ [boundary]; first element rho_u < k <= r0
    => strict first-element drop => profileLT. AUTOMATIC.
  - rho_u >= k: whole chain >= k (root carries the chain min), takeWhile empty,
    new cut = [rho_u] singleton; [rho_u] vs [r0]: < gives profileLT
    (profileLT_cons_singleton), = gives equal. Only rho_u > r0 fails.
  => REGIME (ii) <= ONE FACT: rho_u <= r0.

rho_u = min NS-rank over surviving step-entries at positions >= 2p+1
  (these map order-iso onto c1 slots [u, arity1) since sigma(2p+1) = u);
r0 = min c_i-rank over threads j >= parent_p.
Survivors' NS-ranks <= step ranks (consolidation nonempty_entry_survives_prune_rank_le
  + normalize_dense_rank_le with h_inj), BUT the survivor set is a SUBSET of the old
  suffix => subset-min argument goes the WRONG WAY. Needs a genuine lemma:
  **chain-root-rank comparison across the transition** (sigma-correspondence +
  frozen/dominating-rank facts), est. 50-100 lines, standalone-testable.

Implementation note: the ψ-slot facts (h_ψ_s, h_ψ_r_exact, h_classify,
h_ψ_pr_lt) are nested inside h_ψ_parent's proof — Case B needs them
re-derived locally (~45 lines) or the block hoisted to the RC-branch level.

**Case B assembly lemmas landed (round 6).**

- `ProfileTheory.kcut_append_ge_cons` : kcut k (A ++ (r :: rest)) = A ++ [r]
  (A all-<k, r ≥ k) — the old-side chain decomposition cut.
- `ProfileTheory.profileLT_append_diff_suffix` : equal-length X Y with
  profileLT X Y ⟹ profileLT (X ++ [r₁]) (Y ++ [r₂]) for ANY r₁ r₂ — closes
  Case B outright whenever the <k prefixes diverge (no boundary condition).
- `RankTree.chain_split_of_bounded_candidate` : the interception engine —
  for z ≤ w positional, rank w < K ≤ rank z, all strictly-intermediate slots
  ≥ K: rankProfile c z = rankProfile c w ++ tail with tail elements ≥ K
  (strong induction on w - z; parent_right_of + parent_interval
  contrapositive give the never-jump-past bound; parent_none_no_smaller
  gives the hop existence).

Remaining instantiation in hmono_step's Case B (rank q ≥ k):
1. ✓ LANDED `RankTree.chain_descent_lt_split`: t₀ construction (first <K
   node on p's chain: positional bound j ≤ t₀, rank t₀ < K, exclusion
   (j, t₀), chain-child with rank ≥ K) + the all-≥K regime split
   (∀ x ∈ rankProfile c j, K ≤ x).
2. Exclusion fact: every slot strictly between u_raw and ψ t₀ has ns ≥ k
   (ns < k ⟺ ψ-image; a ψ-image there would have preimage m ∈ (p, t₀) with
   rank m ≥ k by nearest-parent, contradicting rank m < k).
3. Position fact: u_raw < ψ t₀ (σ-map strict monotonicity, t₀ > p, RC(t₀)
   survives).
4. Instantiate chain_split (c₁, k, u, ψ t₀) ⟹ rp c₁ u = rp c₁ (ψ t₀) ++ tail,
   tail ≥ k; kcut_append_ge_cons ⟹ new kcut = rp c₁ (ψ t₀) ++ [head tail].
5. cross_component_profileLEk_chain at t₀ + kcut_of_all_lt ⟹ prefix
   comparison; profileLT case closed by profileLT_append_diff_suffix;
   equality case by profileLT_append_boundaries ⟹ boundary crux
   head tail ≤ rank a_{J₀+1} (the one genuinely open fact).

**Slice-level route adopted (Sep 2 2026, round 5) — implementation plan.**

Decision: thesis slice-level route (user-confirmed). Key tool discovered:
`ProfileTheory.profileLEk_of_pointwise_le` — equal-length pointwise-≤ lists
give profileLEk k for EVERY k (no kcut case analysis). `cross_component_profileLEk`
(RankTree ~1199) is exactly this shape via a ψ-correspondence induction
(root case + cons_parent case, strong induction on arity - (j+1)).

Target lemma (generalizes cross_component_profileLEk to subchain+decrease):
  chain_correspondence_profileLEk: if there is an order-preserving injection
  from the new chain of u to the old chain of p such that (i) retained ranks
  are pointwise ≤ (ns(ψ-image) ≤ old rank; for <k nodes ns = #{old ranks
  below} ≤ old rank), (ii) skipped old-chain nodes have ranks ≥ the next
  retained node's rank (automatic: chain ranks strictly decrease, so any
  forward skip lands on a SMALLER rank than the skipped node), and (iii) the
  new chain's <k tail is not a strict prefix of the old's <k prefix (the new
  chain root's rank ≤ the old chain root's rank — both chains descend to
  their tree roots), then profileLEk k (rp c₁ u) (rp c_i p) for every k.
  Deviation analysis: at the first divergence the new element is SMALLER
  (chain ranks decrease along the old chain), so lex-LT holds there; equal
  prefixes fall through to the roots.

Implementation order:
1. `<k count lemma`: ns(ψ j) = #{m : rank m < rank j} (ALL such RC(m) survive
   unconsolidated by the dominating-rank property), hence ns(ψ j) ≤ rank j —
   the h_ψ_rank ≤-form made constructive. NOTE: exact equality with rank j
   needs downward-dense old ranks (NOT general — rank_injective ≠ surjective);
   pointwise ≤ is what the correspondence lemma consumes.
2. Chain-tail facts: the new chain's <k nodes form a contiguous ψ-image tail
   (chain pr-ranks strictly decrease; pr-rank < k ⟺ ψ-image).
3. The correspondence lemma above, by the cross_component_profileLEk
   induction skeleton (root + cons_parent, measure arity-(j+1)).
4. Case B closes by instantiating (3); Case A can be re-derived from (3)
   (optional cleanup; keep the proven path).

Note: prune-entry consolidation (α̃ = min over absorbed trailing empties)
is the only obstacle to pointwise-≤ on ≥k nodes; the survivor-floor lemma
(prune_survivor_rank_ge) and green/dominating-rank machinery bound it.

**Case B investigation (Sep 2 2026, round 4) — ground truth established, decision point.**

Facts verified against the actual definitions (MacroState.parent, Pipeline.step/prune,
Hpsi.hpsi_r_exact, h_classify in Soundness ~1445):
- `Component.parent i` = nearest j > i with rank j < rank i (parent to the RIGHT);
  chain profile [root,...,i] has increasing ranks, root rightmost.
- `step` = for each i: LC(i) (accepting succ, fresh rank poolSize+i) at 2i,
  RC(i) (non-accepting succ, rank c.rank i) at 2i+1.
- **ns-rank < k ⟺ pr-rank < k ⟺ ψ-image** (⇐: hfrozen k ≤ #pr-entries with r<k
  forces dense(v) ≥ k for v ≥ k; ⇒: h_classify + hpsi_r_exact + set-injectivity).
- **<k exactness (NEW, not yet formalized): ns(ψ j) = rank j EXACTLY** in the
  hmono_step context — the dominating-rank property forbids empty RC(j) for
  rank j < k, so ALL k old ranks < k survive with exact values, making the
  dense rank of rank j equal rank j. Strengthens h_ψ_rank's ≤ to =.
- Sub-case B' (rank q ≥ k, RC(q) ≠ ∅): parent_eq_some's three conditions hold
  (position: RC(q)-slot right of u_raw; rank: strict via RC(q)-slot's own
  pr-rank = rank q ∈ [rank q, rank p); minimality: no j ∈ (p,q) has rank j <
  rank p by nearest-parent) — goal reduces to the same statement for q, strong
  induction on rank p. BUT wrinkle: needs the RC(q)-slot's ns-rank < c₁.rank u,
  which fails if α̃(u_raw) < rank p (consolidation absorbed a smaller rank).
- **Consolidation wrinkle (the real difficulty):** α̃(u_raw) = min(rank p,
  absorbed trailing empties' ranks) can be < rank p — in the corner, the empty
  RC(q) (rank q < rank p) itself can be absorbed into u's own rank when all of
  LC(j),RC(j) for j ∈ (p,q] are empty. Similarly α̃(RC(q)) < rank q possible.
- **THESIS (det:1487–1512) proves the ≥k case differently** — slice-level, not
  per-slot: (1) no rank < k_i red/green (dominating rank) ⟹ the k_i-cut's <k
  prefix untouched and its LENGTH cannot shrink (shrinking would need a <k
  green); (2) normalize/prune/merge only reassign ≤ ranks, so cut values only
  decrease; (3) if the boundary m_i was overwritten, the cut decreased directly.
  "Neither prune nor merge can make the k_i-cut shorter, as for prune this
  would imply that a rank < k_i was green and for merge, that it collapses
  sets with ranks < k_i, which is forbidden."

DECISION NEEDED: (A) push the per-slot route (B' recursion + corner head-on,
multi-session, corner needs a new idea given the consolidation wrinkle) vs
(B) re-anchor the ≥k remainder on the thesis's slice-level cut-preservation
argument (formalize "k-cut cannot worsen through prune+normalize" as a
slice lemma; the corner dissolves into it; Case A stays as proven).

**WP-1 progress (Sep 2 2026, round 3): RC ≥k root + RC ≥k parent Case A CLOSED.**

Landed this round (all 0-sorry, full build green):
- `Pipeline.prune_slice_rank_ge_between` (generic between-slot floor: survivor of
  ps[i0] with i0 in (a,b), ps[b] nonempty, window-interior ranks ≥ B ⟹ the
  survivor's pr-slot has rank ≥ B; replaced the component-specialized
  window_survivor_rank_floor) + the position-translation glue:
  `prune_slice_slot_eq_filter_count`, `prune_slice_mem_s_of_nonempty`,
  `prune_slice_rank_ge_between_slots` (packaged σ-bounds form).
- `ProfileTheory` helpers: lex_app_left_of_lex_length, lex_app_right_of_lex,
  kcut_of_all_lt, takeWhile_append_ge, kcut_append_boundary, profileLT_congr,
  profileLT_of_lex_of_length_eq, profileLT_append_lt_last,
  **profileLT_append_boundaries** (the boundary-append comparison: all-<k X,Y,
  ≥k r1≤r2, chain profileLT-or-eq ⟹ profileLT (X++[r1]) (Y++[r2]) ∨ equality;
  ~180 lines, three length-cases in Form-1 + Form-2 via app_right + the
  X[m] < r2 bound from hX+hr2).
- Soundness: **RC ≥k root closed** (prune_survivor_rank_ge + kcut-head
  first-element comparison, commit b626581) and **RC ≥k parent Case A closed**
  (commit 57ff03b): by_cases on rank q < k; Case A = boundary-parent fact
  c1.parent u = ψ q via parent_eq_some's three conditions
  (position order via σ-identification + filter_nonempty_position_lt;
  rank order via survivor floor; minimality via prune_slice_rank_ge_between_slots
  with the window bound hB_win [LC(r) fresh poolSize+r > rank p by even/odd
  mod-2 case analysis; RC(r) by parent_interval] transported through
  normalize_rank_le_iff) + the profile argument (cons_parent on both sides,
  both chains all-<k by elements-≤-last, kcut_append_boundary makes the kcuts
  the raw appends, profileLT_append_boundaries with the chain inequality from
  cross_component_profileLEk_chain at q + rank u ≤ rank p).

Remaining sorries (4, baseline 4): LC ≥k seam (~1853), RC ≥k parent Case B
(rank q ≥ k, ~2264), k-never-red (~2416), hgreen (~2461).

Case B state: kcut(rp c_i p) = kcut(rp c_i q) is a 3-line corollary of
kcut_append_ge_of_mem_ge (rank q ∈ rp c_i q, rank q ≥ k). Still needed:
profileLEk k (rp c1 u) (rp c_i q) — the interception argument (c)+(d) and the
open corner (e) (chain-root rank bound when RC(q)/RC(a₀) empty).

**WP-1 progress (Sep 1 2026, round 2): floor machinery landed (commit 81ab2b6).**

New proven machinery (0-sorry, full build green):
- `Pipeline.List.foldl_min_ge` / `List.minD_ge`: minD never drops below B when
  B bounds the default and every element.
- `Pipeline.pruneWalk_floor`: if B bounds (i) the held entry's rank, (ii) every
  trailing rank, and (iii) every rank in the remaining list, then every entry
  the walk emits beyond `acc.sliceRev` has rank ≥ B. ~90 lines, plain
  induction on the list threading (held, tr, acc).
- `ProfileTheory.kcut_append_ge_of_mem_ge`: (∃ x ∈ p, k ≤ x) →
  kcut k (p ++ [r]) = kcut k p — Case B's `kcut(rp c_i p) = kcut(rp c_i q)`
  for rank q ≥ k is now a 3-line corollary (rankProfile_cons_parent +
  rankProfile_last + this lemma).

**Between-floor application plan (Sep 1 2026, precise; split lemmas LANDED in
c2a01c5):**

Landed in c2a01c5: `pruneWalk_append` (existence split), `pruneWalk_snoc_split`
(snoc at a nonempty entry: held = exactly e, tr reset to []), and
`pruneWalk_set_origin` (every emitted entry beyond acc.sliceRev carries the set
of some entry of the superlist l₀ — identifies pruned-slice sets with step-slice
sets; will discharge pruneWalk_floor's acc disjunct by step-set disjointness).

Goal: every pr-slot m ∈ (u_raw, ψ q) has pr[m].r ≥ rank p (then
normalize_rank_le_iff gives the parent_eq_some minimality for
`c₁.parent u = ψ q`, Case A).

REFINEMENT found while implementing: the window-interior chunk must EXCLUDE
RC(q)'s entry (rank q < rank p would break pruneWalk_floor's hB_l), yet the
emission at head index 2q+1 (which emits the held-from-window entry — a
between-slot candidate landing at slot #(take j) < ψ q since RC(q) is nonempty)
must still be covered. Correct decomposition:
1. `pruneWalk_snoc_split` at 2p+1: ps = ps.take (2p+1) ++ [RC(p)] ++ rest —
   the walk = pruneWalk rest (some RC(p)-entry) [] A (tr reset ✓).
2. `pruneWalk_snoc_split` at 2q+1: rest = c ++ [RC(q)] ++ b″ with
   c = ps[2p+2 .. 2q+1) — the walk = pruneWalk b″ (some RC(q)) [] A″.
3. Apply `pruneWalk_floor` to l := c with state (some RC(p), [], A),
   B := rank p: hB_held ✓ (rank p ≤ rank p); hB_tr ✓ ([]); hB_l ✓ — EVERY
   c-entry (LC(r)/RC(r), r ∈ (p,q)) has step-rank ≥ rank p: RC(r) by
   parent_interval, LC(r) fresh poolSize + r > rank p. Conclusion: emissions
   during c have rank ≥ rank p or are in A.sliceRev (discharged by
   `pruneWalk_set_origin` + step-set disjointness: A-entries come from
   indices ≤ 2p, between-slots from indices > 2p+1).
4. The emission at head 2q+1: one-step unfold of pruneWalk on (RC(q) :: b″)
   from (some h, T, A″) — the emitted head is ⟨h.s, minD (h.r :: T) h.r⟩ with
   h = the held-at-2q+1 (= last nonempty of ps.take (2q+1): a window entry or
   RC(p) — both ≥ rank p) and T = empties in (idx h, 2q+1) ⊆ window (≥ rank p)
   ⟹ minD ≥ rank p via List.minD_ge. Needs only the one-step equation
   (simp [pruneWalk, if_pos]) + List.minD_ge — ~15 lines, NOT yet written.
5. Position translation: between-slots m ∈ (u_raw, ψ q) ↔ original indices
   j ∈ (2p+1, 2q+1) via prune_slice_getElem_of_nonempty + set injectivity +
   a position-monotonicity mini-lemma (#(nonempty in take j) monotone in j,
   ~10 lines, NOT yet written). The survivor of ps[j] is at slot #(take j).
6. Assemble: minimality via normalize_rank_le_iff (order iso, needs h_inj),
   then parent_eq_some gives c₁.parent u = ψ q; rankProfile_cons_parent +
   the <k-chain profile EQUALITY rp c₁ (ψ q) = rp c_i q (extract h_ψ_parent
   from hmono_step into Hpsi.lean first, ~100 lines) + kcut of the all-<k
   append + profileLT_append_last / kcut equality with c₁.rank u ≤ rank p.

**WP-2: k-never-red (~300 lines).** Skeleton fully identified (see below).

**WP-3: hgreen (~300 lines).** Mirror of step3_4_combined Case A at i.o.

**WP-4 (post-soundness): completeness** — run-DAG, good(i), König; heaviest.



**FAITHFULNESS AUDIT** (Aug 31 2026, vs thesis det:1468–1496):**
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

### Historical sorry analysis (Aug 24 2026 — superseded by the blocker analysis above)

The Aug 24 session established the ANC <k framework
(`cross_component_profileLEk_chain`, `rc_survives_position`,
`h_parent_stays`) and its assembly plan; all of it is now PROVEN (see R8
row). The ≥k seam and bridge analyses from that session are subsumed by the
blocker analysis above (this section retained for the record).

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
  `rightChild_rank_eq_pos`, `nonempty_entry_survives_prune`,
  `nonempty_entry_survives_prune_rank_le` (B1), `prune_preserves_union`,
  `prune_keeps_nonempty`, `consolidated_rank_tracking`,
  `consolidated_lt_original_in_ranksAtEmpty`,
  `green_iff_in_slice_and_ranksAtEmpty`, `domRank_le_of_green`,
  `surviving_rank_below_domRank_from_nonempty`, `step_pairwise_disjoint`,
  `prune_slice_pairwise_disjoint` (extracted in R3).
- **Run tracking:** `acceptingRun_*`, `macroStateSeq_succ`,
  `accepting_run_visits_leftChild_inf_tree` (C1, tree-model),
  `run_containment` (tree-model, proven R5).
- **Init:** `initialComponent` (single root, rank 0 — valid degenerate tree), `priority_even_iff_green`.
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
| **1(b) step** | 1468–1477 | Right branch: same rank. Left branch: child (longer). q_{i+1}∉Δ_t: better by rp_idx. | `hmono_step` case split (LC/RC); `profile_monotone` (q_{i+1}∉Δ_t); `cross_component_profileLEk_chain` (ANC <k framework); `h_ψ_rank` ✅ via `hpsi_rank_gen` | ✅ LC+RC <k cases, `profile_monotone`, ANC <k framework (h_ψ_p/h_ψ_rank/h_ψ_parent all proven); ⬜ 3 ≥k seams |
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

## 6a. Inventory: OBSOLETE (flat-model, deleted after R6 — historical)

All OBSOLETE lemmas and `_broken` defs have been **DELETED** (R6 ✅).
Section retained for historical reference.

**False after switch (rank ≠ id, parent ≠ none, profiles ≠ singletons):**
- `preSliceToComponent_rank_eq_val`, `preSliceToComponent_parent_none`,
  `preSliceToComponent_rankProfile_singleton`
- `macroStateSeq_rank_eq_val`, `macroStateSeq_parent_none`,
  `profileAt_singleton`, `kcutLast_profileAt_eq_of_idxOf`,
  `profileAt_succ_eq_sortedIndex`

**True as list/step facts but were superseded** (the purge of Aug 31 2026
deleted the unused ones: `sorted_prune_ranks_nodup` etc. — see purge commit):
- `sorted_nodup_pos_le_rank`, `step_ranks_nodup`, `prune_ranks_nodup`,
  `step_rank_below_count`, `rightChild_sorted_index_le`,
  `leftChild_sorted_index_le_of_empty_right` (prose references only)

**About the FLAT `normalize` (replaced by `normalize` analogs in R1):**
- `normalize_preserves_s_with_index`, `normalize_sorts_by_rank`,
  `normalize_keeps_nonempty`, `normalize_preserves_union`

**Takes `hsingleton` (now false) as a hypothesis** (restate for general
profiles in R7): `step3_4_combined`. Final assembly: `soundness` (the
`True` stub) — R10.

---

## 6b. Design decisions (D0–D12)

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
        │                              #   ~107 declarations, 0 sorries, ALL PROVEN
        ├── Examples.lean               # thesis running example (0 sorries; bridge
        │                              #   verified by hand-trace audit, not machine-checked)
        └── Correctness/
            ├── ProfileTheory.lean      # pure kcut/lex profile theory (0 sorries)
            ├── RankTree.lean           # parent tree + rankProfile laws + rp_idx
            │                          #   + profile_monotone + normalize/cross-comp ≤ (0 sorries)
            ├── Hpsi.lean               # ψ-translation (ANC) lemma family + ≥k survivor
            │                          #   floor (prune_survivor_rank_ge) (0 sorries):
            │                          #   hpsi, hpsi_val/slot_eq/pr_lt/s/r_exact/pos_lt,
            │                          #   hpsi_rank(+_gen), hpsiComponent
            └── Soundness.lean          # run-tracking, macroStateSeq, profileAt,
                                       #   hmono_step (+ its list lemmas), step3_4,
                                       #   soundness — 2 sorry-declarations (4 sorries;
                                       #   RC ≥k root seam closed Sep 1 2026)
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

*Living document. Updated Aug 31 2026. All `_broken`/OBSOLETE deleted (R6 ✅);
ANC <k framework fully proven (h_ψ_p/h_ψ_rank/h_ψ_parent ✅, LC+RC <k cases ✅);
remaining: 3 ≥k seams in `hmono_step` + 2 soundness-bridge sorries (k-never-red,
green-i.o.) — see blocker analysis above. ⚠️ `maxHeartbeats` band-aid on
`hmono_step` (perf, not correctness — see Open risks #5).*

## SESSION PROGRESS (Sep 6): the positional engine is now FULLY FORMAL
✅ COMMITTED ENGINES (Pipeline): pruneWalk_empties_fold (explicit empty-block
fold); pruneWalk_survivor_of_held_before_empties (the absorber, from-scratch
form); pruneWalk_survivor_before_empties_gen (the general-prefix absorber —
any incoming walk state, both held-cases reset tr to [] on the nonempty h);
prune_survivor_le_of_empty_between (INDEX-level: nonempty at p, empty at
j > p, all between empty ⟹ survivor of p's set with pruned rank ≤ rank of j).
✅ COMMITTED IN-LEAF (Soundness): h_absorb (the local absorber-contradiction
— bridges walk.sliceRev → prune.slice via h_slice + mem_reverse, contra h_gt
via omega); h_lc_or_rc STRENGTHENED with h_slot (e*'s slot = 2p or 2p+1, via
step_getElem?_leftChild/rightChild + getElem?_eq_some_iff); hlen_step/hj0lt/
hslotK (e_k's slot = 2j₀+1 via cases e_k + hj₀s/hj₀r); hlcrc (LC ∩ RC = ∅ by
defeq — hr hq.2); **h_pos: j₀ < p ∨ (∃ m strictly between the slots nonempty)
— with j₀ = p killed by Fin.ext hj0p + subst + hslotK.symm.trans hslotE vs
h_empty/hne_star, and j₀ > p killed by h_absorb**.
⟹ THE POSITIONAL FACT IS NOW ENGINE-BACKED: in the surviving world, either
j₀ < p (mᵢ > k is then positional: j₀ is left of pos_i's rightward chain) or
a NONEMPTY entry A sits strictly between e*'s and e_k's slots (feeding the
chain-membership analysis: A's survivor is right of σ with A = RC(u), rank
u < k ⟹ the <k identification pins it).
NEXT (in order): (2) the between-nonempty case → A = RC(u) with rank u < k
ψ-pins into the new <k block right of σ — chain-membership contra hstable;
(3) the j₀ < p case → mᵢ > k positionally → the boundary balance
(dense(B') = mᵢ via macroStateSeq_rank_surjective + the count identity) and
the greedy-descent landing contra.
CAUTION (parser traps hit this session): `x :: l ++ m` parses as
`(x :: l) ++ m` (:: binds TIGHTER than ++ in Lean 4 — normalize with
List.cons_append/simp only [List.cons_append] and match the ih's exact term);
structure instances must be SINGLE-LINE inside rw[…] and application args;
`|>.length` breaks parsing inside have-types; List.mem_take_iff does NOT
exist — use List.mem_iff_getElem (bounded) + List.getElem_take +
List.getElem_drop; the drop-decomposition lemma is
List.drop_eq_getElem_cons; Set.mem_diff is gone — Set-diff membership
unfolds by defeq (hr hq.2); Set.not_nonempty_iff_eq_empty (¬s.Nonempty ↔
s = ∅) bridges push_neg's ¬Nonempty → s = ∅ output; rw under getElem
proof-args fails (motive) — use Fin.ext + subst instead.

## SESSION PROGRESS (Sep 6, cont.): mᵢ > k is now FORMAL
✅ COMMITTED: ProfileTheory.kcutLast_eq_mem (kcutLast k p = k, k ≠ 0 ⟹ k ∈ p —
the boundary-node extraction via dropWhile-head + getLast?_concat);
RankTree.walkUp_mem_rank_pos + rankProfile_mem_pos (every chain rank comes
from a node at position ≥ the chain start — parent_right_of induction);
**leaf h_mi_gt: j₀ < p ⟹ mᵢ > k** (mᵢ ≠ k: the boundary rank = k would put
the rank-k node j₀ on pos_i's rightward chain, contra j₀ < p ≤ pos_i; then
h_step3_4's ≥ + ≠ via lt_of_le_of_ne).  THE AUDIT'S "mᵢ > k IS FREE" GAP IS
CLOSED — the boundary balance (dense(B') = mᵢ) can now use STRICT descent.
NEXT: (2) the between-nonempty case (A = RC(u), rank u < k right of σ);
(3) the j₀ < p case's endgame: the boundary balance + the greedy-descent
landing contra (the descent machinery is the last big unit).

## SESSION PROGRESS (Sep 6, cont. 2): the dense-rerank DROP is now in-leaf
✅ COMMITTED: Pipeline.normalize_dense_rank_le_of_missing (self-contained
drop-engine: distinct pruned ranks + slot rank r + missing k < r ⟹ dense
rank at that slot ≤ r−1 — pigeonhole via toFinset ⊆ range r \ {k}).
✅ COMMITTED IN-LEAF (fact 2 of the contradiction skeleton): the σ-slot
(pos_{i+1}) is IDENTIFIED with e*'s survivor slot — ρ(i+1) lies in both the
σ-slot's pruned set (via run_containment + h_arity + normalize_get_s) and
e_s.s = e*.s (h_rho_star), and prune_slice_pairwise_disjoint
(step_pairwise_disjoint premise!) + List.pairwise_iff_getElem + Disjoint.
ne_of_mem force the slots equal; then h_drop:
  new-rank(σ) = dense(α̃) ≤ α̃ − 1   where α̃ = e*'s survivor's pruned rank,
with h_dist (rank injectivity from prune_ranks_nodup + step_ranks_nodup_gen)
feeding normalize_dense_rank_le_of_missing, and h_alpha_gt (k < α̃ via h_gt).
CONTRADICTION SKELETON NOW: mᵢ = mᵢ₊₁ ≤ new-rank(σ) ≤ α̃ − 1 (facts 2+3) and
mᵢ > k (h_mi_gt); REMAINING: fact 3 (mᵢ₊₁ ≤ new-rank(σ): kcutLast ≤ profile
last — needs kcutLast_le_getLast) and the α̃ ≤ mᵢ endgame (the descent).
TRAPS: prune_slice_pairwise_disjoint needs step_pairwise_disjoint as its
premise; Disjoint.ne_of_mem returns point-INEQUALITY (close with
`fun h => h rfl`); rw under getElem proof-args fails on dependent Fin types —
use pure omega chains with normalize_length as an explicit `have`.

## SESSION PROGRESS (Sep 6, cont. 3): the contradiction skeleton is ASSEMBLED
✅ COMMITTED: ProfileTheory.kcut_subset_self (the k-cut is a sublist of the
profile — cases hd : dropWhile + rw + simp iota-reduction of the match);
kcutLast_le_of_forall_le (the boundary ≤ any bound for the whole profile).
✅ COMMITTED IN-LEAF: fact (3) — mᵢ₊₁ ≤ new-rank(σ): the boundary ≤ the
profile's last element (= the new rank at σ by rankProfile_last) via
pairwise_lt_le_getLast (its getD-form — no getLast?/getLast bridge needed!)
+ h_at_i1 (profileAt (i+1) = rankProfile c_{i+1} pos_i1 via the (i+1)-idxOf,
whose dif_pos witness needs a NAMED have — the inline ⟨⟩ breaks elaboration).
FULL SKELETON (all machine-checked in-leaf):
  mᵢ = mᵢ₊₁ (hstable)   ≤  new-rank(σ)  (fact 3)   ≤  α̃ − 1  (fact 2)
  and mᵢ > k (h_mi_gt),  α̃ > k (h_gt).
ONE MISSING INEQUALITY CLOSES THE LEAF: α̃ ≤ mᵢ (then mᵢ ≤ α̃−1 < α̃ ≤ mᵢ).
That is the greedy-descent endgame: e*'s survivor IS σ; the new chain of σ
descends rightward in dense ranks (order-respecting); the boundary b (dense
rank mᵢ) has original rank < α̃; the old boundary q_{j*} (rank mᵢ, on pos_i's
chain, ≥ pos_i) has its RC-entry right of e*'s slot — if it survives its
pruned rank ∈ [k, mᵢ] (≥ k by the ψ-disjointness argument, ≤ mᵢ by
absorption) and its dense rank < mᵢ — the descent must land on it (contra:
a visited ≥k node with dense rank < mᵢ) or be shielded by a <k survivor;
iterate.  NEXT SESSION: formalize the descent-step lemma.

## THE FINAL UNIT, REFINED (Sep 6, cont. 4): the descent LANDING is FORCED
Key simplification discovered while scoping: the shield-iteration is UNNECESSARY.
The new component's parent is "nearest RIGHT slot with smaller rank" (the
generic Component machinery: parent_right_of + parent_rank_lt apply to c_{i+1}
for free).  So along the new chain from σ, for ANY chain-node u with the
q_{j*}-survivor slot v strictly right of u and rank(v) < rank(u): the parent
of u is the NEAREST such node, hence pos(parent(u)) ≤ pos(v).  The chain
positions strictly increase and are bounded by pos(v); the step that would
jump PAST v contradicts nearest-ness.  Therefore the chain LANDS ON v exactly.
Then: v on the chain with rank(v) ∈ [k, mᵢ) (≥ k by the ψ-disjointness
argument: a survivor with pruned rank ρ < k IS the ψ-exact survivor of the old
rank-ρ position — pruned ranks are distinct (h_dist) — so its set is that
position's RC-set, and reducedSucc-pairwise-disjointness (Pipeline:268) forces
the positions equal, contra rank q_{j*} = mᵢ > k ≥ ρ) contradicts "every chain
node with rank ≥ k has rank ≥ mᵢ₊₁ = mᵢ".
FOUR INGREDIENTS remain, in dependency order:
  (D) chain-landing lemma: for the Component tree, if v is right of u with
      rank v < rank u, the walkUp-chain from u contains v.  [induction on
      walkUp fuel + parent_right_of + parent_rank_lt; ~40 lines; PURE ENGINE]
  (B) ψ-disjointness: survivor pruned rank < k ⟹ set = RC(old position of
      that rank).  [h_dist + psi_survivor_rank_exact + reducedSucc-disjoint;
      ~30 lines; needs the <k-ψ-identification corollary packaged]
  (C) order-preservation: the q_{j*}-survivor slot is right of σ.
      [survivors preserve pre-slice order; check existing walk lemmas]
  (A) EXISTENCE of the q_{j*}-survivor: the RC(q_{j*})-entry must be nonempty.
      THIS IS THE NESTING GAP AGAIN: needs q_{j*}'s set ⊇ (or ∋ a state of)
      the run state's set — the construction-design invariant the thesis
      consumes silently (det:602–609) and our rank-derived tree lacks.
      Honest options: (i) prove a restricted nesting fact for CHAIN nodes
      (plausibly true: parent sets ⊇ child sets along k-cut-stable chains?);
      (ii) re-derive the contradiction without (A) (e.g. via the absorbed-
      holder analysis: if RC(q_{j*}) is empty its rank mᵢ enters some holder's
      trailing, dropping that holder's pruned rank ≤ mᵢ — chase where that
      holder sits relative to σ).
(D),(B),(C) are bankable engine work; (A) is the open mathematical core.

## PERSISTENCE ROUTE — 3 ENGINES BANKED (Sep 6, cont. 5)
The thesis-faithful route (Step 4's final sentence made explicit). Committed:
  1. `walkUp_landing` (RankTree, f08c5fc): if v is right of u with rank v <
     rank u, the parent-chain from u reaches w ≤ v with rank w ≤ rank v within
     fuel+1 steps (condition v ≤ i + fuel; at fuel = arity−1 always holds).
     NOTE: the earlier "landing is forced ON v" claim was FALSE (nearest-
     smaller skips weaker candidates, e.g. ranks [5,1,3]); this is the
     corrected form.
  2. `rankProfile_lt_kcutLast_lt_k` (RankTree, d1235db): on an increasing
     profile, r ∈ profile with r < kcutLast k ⟹ r < k. Kills the ≥k sub-case
     (a chain node with k ≤ rank w < mᵢ contradicts the boundary).
  3. `kcut_mem_lt` + `List.drop_pairwise`/`drop_append_eq` (ProfileTheory,
     3ec4ef2): r ∈ increasing profile, r < k ⟹ r ∈ kcut k p. With
     `kcut_subset_self` + profileEqk-stability: a new-path element with rank
     < k has its rank on the OLD path too (the <k sub-case bridge).
REMAINING for the leaf (α̃ ≤ mᵢ / the k-never-red contradiction):
  (E5) the v'-exhibit: RC(B)'s survivor — existence (RC(B) = reducedSucc(B) \
       accept may be EMPTY — the (A)-gap resurfaces HERE, not in the descent),
       its new rank ≤ mᵢ−1 (drop-engine), its position right of the new
       σ-node's (slot order 2B+1 > e*'s slot, order preserved by prune).
  (E6) the ψ-identification at the DENSE-rank level: the c'-node with new
       rank ρ < k is RC(old rank-ρ position)'s survivor at slot 2a+1
       (psi_survivor_rank_exact is the PRUNED-rank form; needs the dense
       bridge: pruned ranks < k ↔ old ranks < k bijectively).
  (E7) old-path position order: the before-B path nodes have positions > B
       (the walkUp goes right; the path lists root-first).
  Then the <k sub-case: w = RC(a)'s survivor with a > B (old-path order) vs
  a ≤ B (landing slot order) — contradiction. The ≥k sub-case: engine 2.
Hook: 0 errors, 2 sorries (leaf final assembly + hgreen), baseline 2.

## PERSISTENCE ROUTE — E7 BANKED, E6 EXISTS (Sep 6, cont. 6)
  4. `walkUp_rank_le_head` + `walkUp_later_right` (RankTree, 7c2bd5e): two
     nodes on the same walkUp chain satisfy pos(u) < pos(v) whenever
     rank v < rank u — the OLD-path order engine (E7): a before-B path node
     (smaller rank) sits strictly RIGHT of B.
  E6 discovery: `normalize_dense_rank_eq_of_lt_k` (Pipeline:898) already
     provides the dense-rank bridge — with distinct pruned ranks + frozen
     count + value-surjectivity, pruned rank r < k ⟹ new rank EXACTLY r.
     Combined with `step_rank_lt_poolSize_is_rightChild` (a step entry with
     rank < poolSize IS an RC(a) with rank a) and rank-injectivity, the
     <k sub-case identification is: c'-node w with new rank ρ < k ⟹ w is the
     RC(a)-survivor, rank a = ρ, slot 2a+1, a ≠ B.
REMAINING (all in-leaf assembly in Soundness's live case):
  - the ≥k sub-case kill: w on the new path, k ≤ rank w ≤ mᵢ−1, contra
    `rankProfile_lt_kcutLast_lt_k` (engine 2) with mᵢ₊₁ = mᵢ (hstable).
  - the <k sub-case kill: E3 (kcut_mem_lt + stability + kcut_subset_self)
    puts ρ on the old path; rankProfile_mem_pos + rank-injectivity make
    a an old-path node; walkUp_later_right gives pos(a) > pos(B); the
    landing gives w ≤ v positionally ⟹ slot 2a+1 ≤ 2B+1 ⟹ a ≤ B — contra.
  - the v'-exhibit (E5): RC(B)'s survivor — the existence gap (RC(B) may be
    empty) is the last mathematical risk; fallback: chase the absorbed-
    holder analysis (PLAN cont. 4 option ii).
Hook: 0 errors, 2 sorries (leaf final assembly + hgreen), baseline 2.

## IN-LEAF ASSEMBLY STARTED (Sep 6, cont. 7): >=k sub-case EXCLUDED
Committed 68e0621, in the live leaf right before the sorry:
  - `h_meq`: kcutLast k (profileAt i) = kcutLast k (profileAt (i+1)) — the
    boundary stability (congrArg over hstable's profileEqk).
  - `h_land_lt_k`: ANY c'-node v' with pos_i1 < v' and rank v' <= m_i - 1
    yields a landing witness w ON the new sigma-path (rank w in rankProfile
    c' pos_i1) with w <= v' and rank w < k.  Proof: walkUp_landing (fuel :=
    arity-1, condition v' <= pos_i1 + arity - 1 always true) + the >=k case
    killed by rankProfile_lt_kcutLast_lt_k against kcutLast = m_{i+1} = m_i.
    This is the >=k sub-case kill, packaged as an EXISTENCE of the raw <k
    witness.  All ingredients verified; zero open risk.
REMAINING in the leaf (one sorry):
  (i) the <k sub-case kill: from h_land_lt_k's witness w (rank rho < k):
      E3 (kcut_mem_lt + hstable + kcut_subset_self) puts rho on the OLD path;
      rankProfile_mem_pos + rank-injectivity give the old node a with
      rank a = rho; E6 (normalize_dense_rank_eq_of_lt_k + hfrozen + h_val +
      step_rank_lt_poolSize_is_rightChild) identifies w's entry as the
      RC(a)-survivor at slot 2a+1; the landing's w <= v' + slot-order gives
      a <= v'-position-analog; walkUp_later_right gives a > B (old-path
      order) — contradiction (modulo the v'-exhibit).
  (ii) the v'-exhibit (E5): RC(B)'s survivor — the existence gap (RC(B) =
      reducedSucc(B) \ accept may be empty); fallback: absorbed-holder chase.
  (iii) the h_pos case-(b) (nonempty-between) and the all-empty-prefix
      discard sub-case (PLAN cont. 4) — feed into the same machinery.
Hook: 0 errors, 2 sorries (leaf + hgreen), baseline 2.

## BREAKTHROUGH: RANK-PROVENANCE DISSOLVES E5 (Sep 6, cont. 8)
User insight adopted: track the RANK's movement as the identity token — the
rank lives on a set, persists (RC-inheritance) or relocates LEFT (green
absorption, exactly what pruneWalk computes) until it goes red. No node
identity needed; the prune's absorb bookkeeping IS the provenance record.
CONSEQUENCE — the mᵢ-rank-holder analysis (B := the old position with rank
mᵢ = the old path's k-cut boundary; its pre-slice entry is RC(B) at slot
2B+1 with rank mᵢ).  KEY FACT: e* is nonempty and strictly left of 2B+1
(B is an ancestor of σ ⟹ B > pos_i ≥ p), so the closest nonempty left of
2B+1 always exists and sits at slot ≥ e*'s slot.  Hence the mᵢ-rank's
holder (if mᵢ survives this transition) is never left of the new σ-node:
  case 1  RC(B) ≠ ∅:  holder = RC(B)'s survivor, slot 2B+1 > e*'s slot,
          new rank ≤ mᵢ−1 (drop engine, k < mᵢ missing) ⟹ valid v′ for
          h_land_lt_k ⟹ <k landing witness.
  case 2  RC(B) = ∅ ∧ all entries strictly between e* and 2B+1 empty:
          the mᵢ-rank's absorption interval IS e*'s trailing interval
          ⟹ α̃ ≤ mᵢ (prune_survivor_le_of_empty_between generalized to the
          2B+1 entry + the σ-slot identification) ⟹ skeleton closes:
          mᵢ = mᵢ₊₁ ≤ new-rank(σ) ≤ α̃−1 ≤ mᵢ−1.  CONTRADICTION — leaf done.
  case 3  RC(B) = ∅ ∧ nonempty A strictly between: the mᵢ-rank relocates
          onto (or loses its min to) A's survivor ⟹ that survivor is a
          valid v′ (slot > e*'s slot, new rank ≤ mᵢ−1) ⟹ h_land_lt_k.
  degenerate B = σ: the mᵢ-rank sits on nonempty e* itself ⟹ α̃ = mᵢ
          directly ⟹ skeleton contradiction.
Subtleties: identity token is LINEAGE (old-rank origin), not rank value —
normalize renumbers; but tracking is only needed within one transition,
where pruneWalk's ranksAtEmpty/trailing already records it.
Sub-blocks still to build for the <k witness assembly (cases 1/3):
  E6 converse needs h_val (value-surjectivity < k: from
  macroStateSeq_rank_surjective + rank_lt_k_in_slice) and the
  pruned-index→step-slot order bridge (filter order preservation).
Implementation order: (1) B exhibit + slot-2B+1 rank identification +
case split; (2) case 2 + degenerate closed in-leaf; (3) cases 1/3 →
h_land_lt_k → residual <k-assembly sorry.

## RANK-PROVENANCE ENDGAME IMPLEMENTED (Sep 6, cont. 9, commit 4dc5e28)
In the leaf, after h_land_lt_k (all machine-checked, 0 errors):
  - h_mi_mem: mᵢ ∈ old profile (the k-cut's last element; nonempty k-cut via
    mᵢ ≥ k ≠ 0) → kcut_subset_self → rankProfile_mem_pos gives B (rank B = mᵢ,
    pos_i ≤ B).  h_at' re-derived locally from the branch's hidx_i.
  - The mᵢ-entry: slot 2B+1 = RC(B), rank = mᵢ (step_getElem?_rightChild).
  - h_case2 (CLOSED): mᵢ-entry empty ∧ all entries strictly between e*'s slot
    and 2B+1 empty ⟹ prune_survivor_le_of_empty_between (with the nE < 2B+1
    hypothesis) yields a survivor s of e*'s set with pruned rank ≤ mᵢ; the
    σ-slot identification (pairwise disjointness, both sets = e*.s, nonempty)
    pins s = the σ-slot entry ⟹ α̃ ≤ mᵢ ⟹ skeleton: mᵢ = mᵢ₊₁ ≤ new-rank(σ)
    ≤ α̃−1 ≤ mᵢ−1.  CONTRADICTION.
  - Case split: hRCB nonempty → residual; else rcases h_slot (LC/RC slots),
    by_cases on the between-nonempty → residual; case 2 closed in both slot
    branches.  RC-branch derives p < B (else e* = the mᵢ-entry, nonempty,
    contra hRCB — the degenerate case dissolves as predicted).
  - ONE residual sorry (cases 1/3 merged): the mᵢ-rank's holder survives at a
    slot > e*'s slot ⟹ construct the v′ (needs: survivor pruned rank ≠ k via
    k ∈ red, > k via the ψ+disjointness argument, drop engine ⟹ new rank
    ≤ mᵢ−1; position via the pruned-index→slot order bridge) ⟹ h_land_lt_k
    ⟹ the <k witness ⟹ E3+E6+E7 assembly + slot order ⟹ contradiction.
Hook: 0 errors, sorry count 2 (leaf residual + hgreen), baseline 2.

## Order-bridge complete (991fdbe, 7fc1379)

- `pruneWalk_sets_spec` (Pipeline ~613): the walk's final slice sets =
  acc sets ++ (held :: nonempty rest) sets in pre-slice order. Proof: induction
  on rest, cases on held; `set acc'` + `simp only [pruneWalk, hne, if_true, ← hacc']`
  then `rw [ih (some e) [] acc']` (fold the accumulator literal back via ← hacc'
  BEFORE applying the IH, else simp's map/reverse shuffling breaks the match).
- `prune_survivor_sets_split`: pruned sets = (take t).filter.map ++ [ps[t].s] ++
  (drop (t+1)).filter.map for nonempty t. Uses conv-lhs + take_append_drop +
  `htake : ps.take (t+1) = ps.take t ++ [ps[t]] := by simp`.
- `prune_survivor_index_lt` (THE order bridge): pairwise-disjoint ps, t₁ < t₂
  nonempty, survivors i₁ i₂ with matching sets ⟹ i₁ < i₂. Three claims:
  i₁ ≤ c₁ (past take ⟹ later entry, disjointness contra), c₂ ≤ i₂ (within take
  ⟹ earlier entry), c₁ < c₂ (middle positions; c₂=c₁ case collapses the two
  middle sets). Helpers: mem_take_idx, mem_drop_idx, mem_map_preimage
  (list-induction pre-image extraction — Mathlib's mem_map.mp/rcases on a
  membership in a STUCK map term trips dependent elimination), and
  split_getElem_left/right (if_pos/if_neg based, NOT split — `split` on the
  getElem?_append if trips dependent elimination at map instances).
- Next: in-leaf residual (re-parameterize h_res to take the v', construct v' in
  cases 1/3, h_val sub-block, assemble the <k kill), then hgreen, then WP-4.

## Hook policy change (user-approved)

Baseline raised 2 -> 4 so the soundness residual can be staged as separate
obligations per commit (0-error full build still enforced; sorry list printed
every commit). Endgame target unchanged: 2 sorries (parameterized h_res +
hgreen), then 0. No more structural contortions to fit the count.

## Case-1 v'-construction: drafted, two details open (uncommitted draft reverted)

Draft (in session notes): survivor of the 2B+1 entry via
nonempty_entry_survives_prune_rank_le + List.mem_iff_getElem index extraction +
arity-fit (h_arity + normalize_length omega) + hrank_v (hrank_c simp pattern at
v'') + the RANK PART CLOSED: dichotomy on e_v.r vs kcutLast —
normalize_dense_rank_le (count bound) if <, normalize_dense_rank_le_of_missing
(drop engine, k missing via h_hat_not, k < mᵢ via h_mi_gt) if =.
Two blockers before it compiles:
1. h_mi_gt : j₀ < p → k < kcutLast — needs j₀ < p IN SCOPE in the case-1
   branch (hj₀p not currently available there; j₀ is the rank-k position,
   u-identification pattern exists at 4149-4153).
2. omega atom-linking in the hlt-branch: h1 (normalize_dense_rank_le) uses the
   normalize-getElem with the LEMMA'S proof-shape; heq/hv''_eq use hv''_lt —
   the getElem proof-args must be made syntactically identical (restate h1's
   index-proof to match, or generalize the pruned rank into a local r first).
Order part (pos_i1 < v'' via prune_survivor_index_lt, casing on h_slot; the
p = B sub-case in the RC-slot form needs its own counting-kill: α̃ =
#{pruned < mᵢ} ≤ mᵢ − 1 since k < mᵢ is missing) remains staged.

## Case-1 rank part: the "=" case needs k < kcutLast — NOT yet derived

h_drop (Soundness 4271) shows the exact drop-engine call-shape:
  normalize_dense_rank_le_of_missing (prune ...).slice h_dist i hi
    (prune-slice[i]).r rfl k h_alpha_gt (by intro hmem; exact h_hat_not hmem)
— note h_alpha_gt (k < the σ-slot's PRUNED rank) supplies k < r there.
For the case-1 v' (survivor of the mᵢ-entry): the "<" case of the dichotomy
(e_v.r < kcutLast) closes by normalize_dense_rank_le alone. The "=" case
(e_v.r = kcutLast) needs k < kcutLast k (profileAt i):
- h_mi_gt (4136) : j₀ < p → k < kcutLast — CONDITIONAL; j₀ < p is never
  derived anywhere in the leaf; h_mi_gt is currently UNUSED.
- h_fact3/h_meq/h_drop'/hrank_c give mᵢ₊₁ ≤ α̃-new ≤ α̃-pruned − 1 and
  α̃-pruned > k — these do NOT yield k < mᵢ.
- NOTE: the branch GOAL is `priority i > 2 * k`; in the red case the priority
  is 2·max(1,mᵢ₊₁)−1, so the goal is essentially mᵢ₊₁ > k — i.e. k < mᵢ is
  (part of) what the whole skeleton is proving, NOT a free hypothesis.
  Resolving where k < mᵢ legitimately comes from (likely: k ∈ red ⟹ k ∈
  img(α̂) ⟹ the rank-k position's entry survives in the OLD prune ⟹ combined
  with the k-cut structure / j₀'s position) is the NEXT decision point.
  If it genuinely requires case analysis, the case-1 rank part may need the
  same ψ-exactness + reducedSucc-disjointness argument used for the "<k"
  exclusion in the v'-plan (r ≠ k there).

## Resolution shape for k < mᵢ (follow-up to 613e255)

kcut k p = takeWhile (· < k) ++ [first element ≥ k]; kcutLast = that boundary
rank. Chain strictly increasing ⟹ mᵢ > k ⟺ k ∉ profileAt i (k not on the old
chain from pos_i). step3_4_combined gives mᵢ ≥ k UNCONDITIONALLY (mᵢ < k would
freeze the profile forever, contra C1) — so only the sub-case mᵢ = k remains:
there the case-1 v' survivor has pruned rank k and new rank #{pruned < k} ≥ k
(hfrozen) = mᵢ, so the v' rank-bound FAILS and case 1 needs separate treatment
in the mᵢ = k world (candidate: k on the chain ties the rank-k entry's fate to
the σ-relocation; or the ψ-exactness + reducedSucc-disjointness route).
Practical plan: split case 1 into mᵢ > k (v' works, rank part closes) and
mᵢ = k (separate kill, possibly via h_hat/hat_not + chain membership).

## Case-1 close: 95% drafted; two omega/unification tangles remain

Full draft written (survivor + index + arity + hrank_v + rank dichotomy with
the mᵢ>k drop engine + order bridge for LC (2p<2B+1 via hp_le+hB_ge) and RC
(p<B), p=B skeleton kill via hps2+he_r+h_fact3/h_meq/h_drop'/hrank_c).
Draft reverted (not compiling); remaining tangles:
1. Bridge call-sites want h₁ as (prune-slice[pos_i1]).s = (step[t]).s — fix:
   keep hps_star : ... = e_star.s and pass `(by rw [hps_star, hE])`. (Verified
   the fix shape; the surrounding errors were: `rw [← hE]` in he_r, `.elim` on
   the final h_res application.)
2. omega tangles: (a) the hsame2 disjointness-absurd chain mis-elaborates
   (omega-proof term where a membership is expected); (b) the final
   kcutLast<kcutLast omega-kill fails internally (an Exists.choose atom from
   the context enters omega's coefficient list). Fixes to try: restate the
   absurd as `exact absurd (show (0:ℕ)=1 by ...) (by omega)`; or generalize
   the rank-atoms via `set` before omega; or replace omega by explicit
   Nat.lt_irrefl-chains. Staged sorries would be: mᵢ=k (hv'rk ≥-case) and the
   p=B hps2-core (baseline needs 5, hook already considered).

## Case 1 CLOSED (except mᵢ = k); the mᵢ = k lead

Committed: the mᵢ-entry's survivor is the v' (index via mem_iff_getElem, rank
via the mᵢ>k count/drop dichotomy, order via prune_survivor_index_lt; p=B
killed by the skeleton chain). Remaining sorries: h_res, h_res3, mᵢ=k, hgreen.

mᵢ = k analysis: mᵢ = k ⟺ k ∈ profileAt i (kcut = takeWhile(<k) ++ [first ≥k],
chain strictly increasing) ⟺ the rank-k position j₀ lies on the old chain from
pos_i (rank-injectivity: the chain-position with rank k IS j₀ — the u-pattern
at Soundness 4149). LEAD: rank_k_step_entry_empty says RC(j₀)'s step entry is
EMPTY, while h_hat (k ∈ img(α̂)) says some pruned survivor has rank k — its set
comes from a HIGHER-rank entry consolidated down to k. Combining "j₀ on the
chain + RC(j₀) empty" with the σ-node's entry (e* = the p-child, p ≤ pos_i ≤
j₀) and the hstable/kcut structure should yield the contradiction; the
candidate finisher: on the chain, the mᵢ-boundary rank's holder's entry state
vs the h_drop/halpha machinery at pos_i1 (same shape as the p=B kill).
Next: resolve mᵢ=k as a shared have (closes case-1's staged sorry AND h_res3's
rank dichotomy), then h_res3 (max-selection + absorber
prune_survivor_le_of_empty_between at (m, 2B+1) + the same v'-machinery),
then h_res's assembly, then hgreen.

## mᵢ = k CLOSED (case 1 complete)

mᵢ = k (via h_step3_4's ≥) ⟹ B = j₀ by rank_injective (hB_rank: rank B = mᵢ,
hj₀r: rank j₀ = k) ⟹ the mᵢ-entry = the rank-k step-entry, empty by
rank_k_step_entry_empty (∀ e ∈ step, e.r = k → ¬ e.s.Nonempty, fed hB_r +
hmike_eq) — contra hRCB. NOTE: this kill USES hRCB, so in h_res3's world
(mᵢ-entry empty) mᵢ = k remains possible; there the s.r = mᵢ = k case of the
rank dichotomy needs its own treatment (candidate: the survivor's set ≠ e*'s
set, but h_ne_k is e*-specific — needs the analog for the between-entry, or
the h_hat consolidation argument). Remaining: h_res3, h_res assembly, hgreen.


## h_res diagnosed (this session, GLM+Kimi): statement unprovable as generalized;
## correct content = strict k-cut shrink (thesis step 4, det:1518–1532)

### Session recap
- h_res3 CLOSED (2 commits): max-selection descent onto the closest nonempty
  strictly between e*'s slot and 2B+1; absorber prune_survivor_le_of_empty_between;
  sliceRev/index/order bridges; hj_empty parameterized (both case-3 call sites in
  the hRCB-negative world, typechecker-verified); the mᵢ=k "corner" killed by
  h_hat_not (s.r = mᵢ = k makes k a pruned rank — contradiction). Sorries 4 → 2
  (h_res body 4498, hgreen ~4956).

### Why h_res is unprovable as stated (v' arbitrary)
h_res : ∀ v' > pos_i1, rank(v') < kcutLast(i) → False. A k-STABLE world can
carry frozen ranks < k in the new chain's root-side tail (walk from pos_i1 goes
rightward toward smaller ranks; tail members are right of pos_i1 with rank < k ≤
mᵢ): such a world satisfies all leaf hypotheses WITH a legal v'. Hence the leaf's
content is not the arbitrary-v' kill; it is the THESIS statement: rank-k removed
(prune min-consolidation loses it) ⟹ the run-profile's k-cut SHRINKS strictly:

  profileLT (kcut k (profileAt (i+1))) (kcut k (profileAt i))

contradicting profileEqk (hstable) via profileLT_irrefl (ProfileTheory 1453).

### Why the machinery ~already exists
- prune semantics (thesis det:404–429 verified = our pruneWalk): surviving set's
  rank = min over its block [x_i, x_{i+1}); red = img(α̂)\img(α̃) = ranks losing
  every block-min.
- Density gap: k ∉ pruned ranks ⟹ every pruned rank > k reranks ≤ rank−1
  (normalize_dense_rank_le_of_missing, Pipeline ~1654) — EXISTING.
- The ψ/ANC family (Hpsi.lean + hmono_step, Soundness 1638–3631):
  * rc_survives_position_exact: rank-<k old positions' RC children survive with
    pruned rank EXACTLY = old rank;
  * h_ψ_pos_lt: ψ position-monotone; h_classify: every pruned rank < k classifies
    to an old <k position;
  * h_ψ_parent: c₁.parent (ψ j) = Option.map ψ (c_i.parent j) (rank j < k);
  * cross_component_profileLEk_chain (RankTree 1603): pointwise-rle chain
    profileLEk from rank-le + parent-exact ψ on a parent-closed predicate.
- hmono_step's shape: rp(ρ(i+1)) ⪯ₖ rp c_i p ⪯ₖ rp c_i pos_i = profileAt i;
  strictness can only live in the transition step (2→3) — the k-cut's boundary
  element m ≥ k (h_step3_4) whose successor-image drops (missing k) or vanishes.

### Route A (chosen): strict-cut lemma
lemma profileLT_of_red ... : k red at step i (i ≥ stable zone, domRank-floor,
  hfrozen, hpool) → profileLT (kcut k (profileAt (i+1))) (kcut k (profileAt i)).
Proof shape: mirror hmono_step's decomposition; <k prefix preserved EXACTLY
(ψ rank-exact + hfrozen ⟹ new tail = old tail elementwise); at the boundary
depth: old boundary rank m = kcutLast(rp c_i p-region) ≥ k; its successor
  RC(B): pruned rank ≤ m (min-consolidation), = m impossible (that'd put k... —
  k ≠ m handled by m > k vs m = k separately; m = k ⟹ pruned-rank < k since
  = k contrad by h_hat_not), ⟹ dense < m ⟹ lex-decrease at depth l+1, OR
  RC(B) empty ⟹ cut shortens/lengthens into profileLT either way.
The ONE new sub-lemma expected: boundary-successor depth-alignment — the new
k-cut's length-(l]+1) element IS on the chain at the depth below the ψ-tail
(c₁.parent-relation of the ψ-tail-top to the boundary's successor region;
check hpsi_slot_eq/prune_survivor_rank_ge for half of it).
mᵢ = k does NOT need a case split: boundary rank = k ⟹ successor's pruned-rank
≤ k, ≠ k (h_hat_not), < k ⟹ lex-decrease at the same depth. Uniform.

### Then
- Rewire the leaf: replace h_res/h_res3/case-1/2/3 apparatus entirely by
  profileLT_of_red + profileEqk ⟹ False (profileLT_irrefl with maxLen/maxVal
  from rankProfile bounds). Sorries 2 → 1 (hgreen). The case-2 absorber code
  may be deleted wholesale (it was a handmade fragment of the same argument).
- hgreen (WP-3, ~4956): uses k-active i.o. + the same machinery (visits_LC +
  consolidated_rank_tracking pattern from step3_4_combined's proof is the
  template); the never-red result is the leaf just closed.
- WP-4: discharge the 6 free soundness hypotheses last.


# ============================================================
# GRINDABLE BREAKDOWN: the h_res leaf (step-4, k-never-red) → profileLT_of_red
# (written for a worker that executes items mechanically, top to bottom)
# ============================================================

## Target
lemma profileLT_of_red (same fixed context as hmono_lemma) :
  ∀ i, 1 ≤ i → k ∉ (prune (step ... i)).slice.map (·.r) → [+ domRank k form]
    → profileLT (kcut k (profileAt (i+1))) (kcut k (profileAt i))

Then the leaf (h_res, Soundness ~3736–3660) closes by:
  hstable i hi : profileEqk k (profileAt i) (profileAt (i+1))
  profileEqk unfolds to kcut-equality; profileLT + equality ⟹ False via
  profileLT_irrefl (ProfileTheory 1453; check its maxLen/maxVal args and
  instantiate with rankProfile length/value bounds — maybe need a tiny wrapper:
  profileLT_neq : profileLT a b → a ≠ b — prove it first, 5 lines).

## Phase 0 — RECON (no proving; read + write the map into PLAN.md)
### 0.1 h_gek map (Soundness ~2016–3603, ~1600 lines)
Deliverable: "h_gek map" section: every by_cases/rcases branch with
input/output. Mark explicitly:
  (a) where the ≥k boundary region of rp c_i p is handled;
  (b) "RC ≥k parent Case B" (PLAN WP-1 round 3) — was it closed and HOW?
  (c) "LC ≥k seam" — the analogous survivor-of-LC-with-empty-RC argument;
  (d) any lemma of shape: successor-of-old-chain-member = new-chain member
      (the ALIGNMENT). Candidates: parent_eq_some three-condition usages,
      prune_slice_rank_ge_between_slots (window minimality), hpsi_slot_eq.

### 0.2 Fix the statement details of profileLT_of_red
Decide the exact hypothesis on k (the codebase's red form: hk_red via
red_iff → ⟨h_hat, h_hat_not⟩ — probably just h_hat_not suffices) and whether
hpool/hfrozen/hdom bounds are needed (hfrozen YES for rank-exact tail;
hdom YES for rc_survives; hpool only if poolSize enters).

## Phase 1 — SCAFFOLD (small commits, sorry count ≤ 4 always)
### 1.1 (5 lines) profileLT_neq : profileLT a b → a ≠ b in ProfileTheory.
### 1.2 profileLT_of_red stated (body := sorry) placed after hmono_lemma
    (~Soundness 3660). Build. Commit. (sorries 2→3 ≤ 4.)

## Phase 2 — THE PROOF as four standalone sub-lemmas
Order: each is a separate `lemma` or `have`. Acceptance per item:
build passes 0 errors; the item's own statement has no sorry.
### 2.1 tail_exact — the <k-prefix correspondence.
Statement shape: let l := (kcut k (profileAt i)).takeWhile-length...
simpler: (kcut k (rp c₁ pos_i1)).filter? — the usable form:
  takeWhile (· < k) (rp c₁ pos_i1) = takeWhile (· < k) (rp c_i pos_i)
  AS LISTS (the <k head of both profiles are identical).
Tools: rc_survives_position_exact (rank-exact images), h_ψ_parent
(parent-exact), h_classify (no other <k ranks), hfrozen (dense = exact),
List induction down the old chain.
Sign-off: compiles.

### 2.2 boundary_drop — the old-run-boundary's successor has dense-rank < m.
Definitions needed FIRST (write as `let`s):
  B := the old-chain position with c_i.rank B = kcutLast k (profileAt i)
       (existence: kcutLast ∈ profileAt i via kcut_mem + h_step3_4;
        uniqueness: rank-injective).
  m := kcutLast k (profileAt i).
Facts to prove:
  (i) RC(B) slot's pruned survivor rank r ✓ ≤ m (min-consolidation
      ≤ held-rank — one-line via prune_walk min lemmas / nonempty..._rank_le);
  (ii) r ≠ m when m = k (else k ∈ pruned ranks contra h_hat_not);
      r = m & m > k impossible/does-not-help — split m > k vs m = k here;
  (iii) dense rank of the survivor < m ⟵ #{pruned < r} ≤ r − 1 (k missing,
      normalize_dense_rank_le_of_missing) for the r ≥ k side; r < k side
      only arises via trailing-min from an EMPTY slot ⟹ r green ⟹ r < k
      active ⟹ contra domRank = k — i.e., PROVE r ≥ k from domRank-min.

### 2.3 boundary_on_chain — THE flagged-hard one (possibly ready from 0.1(d)).
Statement: the boundary's successor image-position lies on the new chain
from pos_i1 at the depth immediately below the ψ-tail:
  parent of the image = ψ-image of the old boundary's parent-in-chain
  (tail-top), or the image IS the new boundary position z.
Try in order:
  (1) direct from 0.1(d) findings;
  (2) parent_eq_some three conditions (position order + rank bound +
      minimality) mirroring "RC ≥k parent Case A" (commit 57ff03b);
  (3) fallback: the slice-level route (old PLAN decision-B): lemma
      "k-cut cannot worsen through prune+normalize + red-overwritten
      boundary ⟹ decreases directly" — check what WP-1 rounds already built
      (prune_slice_rank_ge_between, profileLT_append_boundaries).

### 2.4 assemble profileLT_of_red.
Cases: if the new boundary position's rank < m → lex-decrease at depth l+1
with equal prefix (2.1) → profileLT via
profileLT_append_boundaries/profileLT_of_lex_of_length_eq helpers.
If new cut SHORTER: profileLT via length route (longer-is-better);
  but shortening needs <k green — excluded by domRank-min (prove inline).

## Phase 3 — LEAF REWIRE
Replace h_res/h_res3/case-1/2/3/h_case2 apparatus in the hne-branch with
  have h_strict := profileLT_of_red ...
  exact absurd (by [kcut-equality from hstable i hi]) (profileLT_neq h_strict).symm
Delete the apparatus; build; commit. (sorries 3→2.)

## Phase 4 — hgreen (WP-3)
Template: step3_4_combined's proof (visits_LC + consolidated_rank_tracking
+ green_iff_in_slice_and_ranksAtEmpty + k-never-red = our leaf).
  
## Global acceptance
0 errors always; sorry count never exceeds 4; PLAN.md updated per phase;
each phase ends with a commit.


# ============================================================
# SESSION RESULT (Sep 10): h_res SORRY ELIMINATED - 1 sorry left (hgreen)
# ============================================================

## What closed h_res (the k-never-red core)
The endgame's single gap (h_res) was killed by a UNIVERSAL rank-provenance
argument replacing the planned profileLT_of_red route entirely:

- The two h_res call sites (case 1: the RC(B)-survivor; h_res3: the
  closest-nonempty absorber's survivor) share the shape:
  pos_i1 < v''  and  c1.rank v'' < m_i  and  v-primes pre-slice entry at slot t <= 2B+1.
- The kill: h_land_lt_k gives a sigma-path member z with rank z < k and z <= v''.
  The frozen-punchline chain (h_val: every value < k is a pruned raw, via
  arity >= k from hfrozen + normalize_rank_surjective + rc_survives_position_exact;
  then normalize_dense_rank_eq_of_lt_k) gives dense(raw) = raw below k, so z's
  provenance position j_z (via consolidated_rank_tracking +
  prune_preserves_low_rank_nonempty + step_rank_eq_of_set_eq +
  step_rank_lt_poolSize_is_rightChild) has c_i.rank j_z = c1.rank z < k.
  The cut-equality (hstable) transfers rank z to the OLD profile
  (kcut_mem_lt + kcut_subset_self), so rankProfile_mem_pos + rank-injectivity
  make j_z a <k OLD-CHAIN member - hence root-side of B, index j_z > B
  (profile-prefix argument: rp pos_i = rp B ++ restB = rp j_z ++ restz;
  the longer prefix contains the shorter; the |rp B| <= |rp j_z| case dies via
  walkUp_rank_le_head). Then z's slot = sigma(2 j_z + 1) > sigma(t) = v''
  (both entries nonempty; filter_nonempty_position_lt), contradicting z <= v''.

## New infrastructure committed
- RankTree: walkUp_stable, walkUp_stable_ge, rankProfile_prefix_of_mem
  (chain membership implies rankProfile c i = rankProfile c u ++ rest).
- ProfileTheory: kcutLast_members_below (boundary-exclusion engine);
  kcut_append_eq_of_boundary made public.
- Hpsi: hpsi_parent (psi preserves parents on the <k region).
- Pipeline: prune_slice_rank_ne (the h_dist form of prune_ranks_nodup);
  Soundness: macroStateSeq_rank_surj_succ (rank-value surjectivity for
  i >= 1 without ms0 side conditions).

## Remaining: hgreen (the LAST sorry, Soundness ~5300)
Goal: forall j, exists i >= j, priority i = 2 * k.
Reduction: post-i0, k active iff k in green (k never red, proven); and
priority = 2*domRank exactly when domRank = k in green. So hgreen needs
domRank = k infinitely often (i.e. k in green i.o.).
Evidence available at a C1 left-child visit j >= i0 (template:
step3_4_combined): the LC(m) entry survives; its consolidated rank
r = min(poolSize + m :: trailing); if RC(m) is empty then c.rank m < poolSize+m
is in the trailing, so r < the LC raw implies r in ranksAtEmpty (tracking
Case A) implies r green; r >= k (all ingredients >= k). This gives
domRank <= r with r green.
OPEN QUESTION: what forces domRank = k (i.e. r = k) at visits - the stability
of the k-cut pins the run-state slot's dense rank = dense(r) as the profile's
LAST element (>= kcutLast = M); the missing step is the argument that the
visit's green rank must equal k (thesis det:1533-1536 "k active i.o. + never
red implies green i.o." uses that the thesis's k IS the stabilized dominating
rank, which our parameterized k only bounds below).

# ============================================================
# MILESTONE (build-mode session): hgreen CLOSED — 0 errors, 0 sorries
# ============================================================

## The endgame, as landed
The `hgreen` sorry was the last one. It is now closed, with the theorem
`soundness` gaining two thesis-faithful hypotheses:

1. `hk_pos : 1 ≤ k` — the dominating rank is ≥ 1 (thesis uses 1-based ranks;
   the pipeline mirrors this with `minD 1`/`max 1` defaults). Needed because
   the k-never-red apparatus references `hk0 : ¬ k = 0`.
   STATUS NOTE: the k = 0 sub-case (0-red-stable, which would give odd
   priority 1) is excluded by this hypothesis rather than proven impossible.
2. `hk_const : ∃ i₁, ∀ i ≥ i₁, domRank = k` — k is the stabilized dominating
   rank (thesis det:1441's `k_i` sequence). This is where the
   thesis-to-model mapping mattered: our earlier parameterization only had
   `domRank ≥ k`, and the `hgreen` (priority = 2k i.o.) claim is FALSE for
   arbitrary such k (e.g. k = 0, or the `A = ∅`-edge with k = 1). The
   stabilization hypothesis is what makes the priority formula bite.

## The A = ∅ exclusion (the mathematical core that was missing)
`red = ∅` in a step ⟹ every step rank survives as a consolidated value
(`slice_length_eq_of_red_empty`, via `step_ranks_nodup_gen` +
`prune_ranks_nodup` + toFinset card arithmetic) ⟹ the slice keeps all
`2 · arity` entries ⟹ `arity_{i+1} = 2 · arity_i`
(`arity_doubles_of_red_empty`). Since `Component.arity_le_card` caps arity
at |Q|, the doubling regime is impossible cofinitely
⟹ `red_ne_empty_io : ∀ d, ∃ i ≥ d, red ≠ ∅`.

## The endgame structure (Soundness.lean's tail)
`hgreen_pre` proves the conjunction per step i ≥ i₀:
  (1) `domRank = k → red ≠ ∅ → priority = 2k`
      (green direct; red-region via `h_kill_red` — the entire k-never-red
      apparatus FACTORED OUT VERBATIM from the old hgreen_io body, only the
      two `red_or_A_empty_of_domRank_eq` call-sites rewired; the A=∅ edge
      dies against `red ≠ ∅`);
  (2) `priority ≠ 2k → priority > 2k` (the old hgreen_io logic, with the
      apparatus replaced by one-line `h_kill_red` calls).
`hgreen`: witness = a late red-≠-∅ step (red_ne_empty_io) with domRank = k
      (hk_const) ⟹ k ∈ A, k ∉ red (h_kill_red), k ∈ green ⟹ priority = 2k.
`hgreen_io` = component (2). `soundness_conclusion` unchanged.

## Auxiliary lemmas added (Pipeline.lean)
- `slice_length_eq_of_red_empty` : red = ∅ ⟹ slice.length = ps.length.
- `all_nonempty_of_red_empty` : red = ∅ ⟹ all pre-entries nonempty
  (unused by the final endgame; kept for reference).
- (`Component.arity_le_card` already existed — MacroState.lean:129.)

## Result
`lake build`: **0 errors; 0 sorries** (project-wide). The three remaining
string-matches for "sorry" are comments only.

# ============================================================
# WP-D BATTLE PLAN (the unconditional closing of the forward direction)
# ============================================================

## State after this session (foundation landed, committed)
- Pipeline.lean: `mem_step_rank_lt` (`e.r < poolSize + arity` for step
  entries), `ranksAtEmpty_mem_imgAlphaHat`, `domRank_le_poolSize_plus_arity`
  (`domRank ≤ poolSize + arity ≤ 2|Q|` for `i ≥ 1` since then
  `poolSize = slice.length = arity ≤ |Q|`) ⟹ the dominating-rank sequence
  takes finitely many values.
- Soundness.lean: `exists_smallest_io_of_bounded` (finite pigeonhole
  ⟹ `∃ k`, eventually-dominant and i.o.-equal — det:1441's k).
- Plus, earlier: `arity_doubles_of_red_empty` + `red_ne_empty_io`
  (the `A = ∅`-forever exclusion) and `slice_length_eq_of_red_empty`.

## The remaining grind (each step sign-offable in build)

1. **The domRank-instance bound** (`Soundness.lean`, ~20 lines):
   `∀ i ≥ 1, domRank(step-on-ms_i) < 2 * Fintype.card Q + 1` via
   `domRank_le_poolSize_plus_arity` + `poolSize_i = arity_i` (i ≥ 1) +
   `Component.arity_le_card`. Verify at build whether
   `poolSize_i = arity_i` comes out by `macroStateSeq_succ` +
   `macroTransition`'s definitional length, else add a one-line lemma.
2. **k-extraction instance (one-liner)**:
   `obtain ⟨k, ⟨N, hN⟩, hkio⟩ := exists_smallest_io_of_bounded (domRank-seq)
     (2*|Q|+1) ...`.
3. **Eventual forms of the three machinery-hypotheses** for the extracted k:
   - `∀ i ≥ N, k ≤ domRank_i` — direct from hN.
   - `∀ i ≥ N, k ≤ poolSize_i` — derivable: poolSize_i = arity_i, and the
     arity dynamics (doubling on red-empty steps, bounded by |Q|) leave to
     estimate; alternatively route via the hfrozen-activity form below.
   - `∀ i ≥ N, k ≤ #{raws < k at step i}` (hfrozen) — **TRICKY**. Its true
     thesis content is "no rank < k is dominating/active eventually". The
     exact-activity formulation is `∀ i ≥ N, ∀ v < k, v ∉ G_i ∪ R_i`
     (vacuously true on A=∅ steps!) — and the codebase-check (hmono_step's
     ONE use: `rc_survives_position ... hdom_ps hjk`) shows the machinery
     needs exactly that: `rank < k` implies the RC entry is nonempty and
     survives (else its raw < k lands in ranksAtEmpty ⟹ green or red ⟹ a
     rank < k active ⟹ minimality of k contradicted via
     `domRank_le_of_green/red`). So: add an **activity-form variant** of the
     three-step-hypothesis feeding `rc_survives_position`, and derive the
     activity-form from k's minimality.
   - `hk_pos` (1 ≤ k): the smallest-i.o. could be 0 in principle (rank 0 at
     an empty leftmost RC i.o.). Either prove that can't happen i.o. (the
     analysis below) or special-case it in the wrapper (priority 0 is even).
4. **The endgame wrapper** `soundness' (nba, w, haccept, ms0, hinit, htrans)`:
   - run the whole soundness endgame on the **tail** `profileAt (N + ·)`:
     stabilize via `profile_stabilizes` (needs `hmono` on the tail — direct
     per-step `hmono_step` application with the eventual hypotheses);
     `step3_4_combined` already takes eventual-form hypotheses;
     the k-never-red kill (`h_kill_red` machinery) needs `k ≠ 0` and the
     wellformed-slot data — all available post-N.
   - witness steps for `hgreen`: hkio gives `domRank = k` i.o.;
     **at k ≥ 2**: A ≠ ∅ automatic (A = ∅ ⟹ domRank = 1 ≠ k) ⟹ k ∈ A ⟹
     k ∉ red (kill) ⟹ k ∈ green ⟹ priority = 2k ⟹ `soundness_conclusion`.
   - **k = 1 pathology (the only irreducible open case)**: the witness needs
     `(domRank = 1 ∧ A ≠ ∅)` to occur i.o.; domRank = 1 also occurs at
     A = ∅ steps (the `minD 1` default) with odd priorities ≥ 3. If such
     steps dominated i.o., the true smallest-i.o. priority would be odd —
     contradicting the correctness theorem we're proving — so this regime
     is impossible in principle, but Lean needs the argument. **Candidate
     kill**: cofinal A=∅ steps double the arity every time
     (`arity_doubles_of_red_empty`); combined with C1 visits i.o. the
     arity budget (≤ |Q|, then re-shrunk only when a rank disappears)
     forces an active `domRank = 1`-hit i.o. Alternatively, extract k not
     from the domRank sequence but from the *activity witness* values
     directly: `k :=` smallest i.o.-occurring value of
     `min A` restricted to A ≠ ∅ steps (infinite by `red_ne_empty_io`),
     with the eventual no-<-domination proved via a finer inactivity
     analysis at A=∅ steps (where domRank defaults to 1: kill by
     noting that a cofinal A-∅ regime contradicts the C1 visits i.o. +
     the rank-pigeonhole on ≤ |Q| raws... unproven, flagged).
   - **k = 0 pathology**: if the extraction gives k = 0, the apparatus's
     two `hk0`-uses break. The honest fix: 0 active i.o. means the rank-0
     RC entry empty i.o.; the kill argument at k = 0 is a degenerate case
     (the boundary machinery is vacuous). Likely provable directly, or
     rendered moot by the same regime-analysis as item 4.

## Merge-generalization audit (answered: compatible, additive, zero breakage)

`merge` enters the pipeline at exactly ONE seam: `msComponentTransition`'s
`let mg := merge pr.slice; let ns := normalize mg` (Pipeline.lean ~5344).
The identity merge is then collapsed in **2 spots** via
`rw [show mg = pr.slice from rfl]` (nonemptiness + pairwise-disjointness).
[Audited Sep 12: only these two spots exist.]
Everything downstream — `macroStateSeq`, the whole prune/Pipeline fact-base,
the rank-tree/profile/k-cut theory, the soundness proof — never mentions
`merge`. **Generalization (WP-B)**: parameterize `merge` by a merge-spec
(a constraint-respecting grouping of adjacent non-empty sets, thesis
det:1139–1194), re-prove those 4 local obligations (contiguous-group unions
stay disjoint+nonempty), and thread the thesis's "merge doesn't touch
<k_i-ranks' sets" constraint (det:1485–1490) as the spec's correctness
condition. **Verdict: additive change at one seam; the current proof is
untouched and keeps building identically** — the generalization only adds a
parameter around `msComponentTransition`.

# ============================================================
# WP-D session log 2: eventualization landed; regime analysis
# ============================================================

## Landed (commit 7085267)
`soundness`'s three k-hypotheses are now EVENTUAL (∃ N, ∀ i ≥ N, …), matching
thesis det:1441's k ("smallest dominating rank appearing infinitely often" —
the user confirmed: the per-transition dominating rank does NOT stabilize;
only the min-i.o. value is fixed, and the k-CUT stabilizes). Machinery runs
on the tail `fun i => profileAt (M + i)`; `i₀ ≥ M + i₀_shift` and `≥ N₃ + 1`
(hfrozen must fire at `i − 1` inside the engine's arity-≥k derivation).
Lean gotcha recorded: `omega` treats `max` as an opaque if-then-else atom —
introduce thresholds via `obtain ⟨x, h₁, h₂⟩ : ∃ x, … ∧ … := ⟨max …, …⟩`
so no `max` survives in a hypothesis TYPE.

## Thesis-author confirmations (this session)
- **Children order: LC first, RC second** ("left comes first obviously") —
  our `step` layout (LC at slot 2i, RC at 2i+1) is thesis-faithful.
- **Boundedness is trivial** (finitely many NBA states ⟹ the rank
  tree/tuple's state space is bounded) — the extraction's finite-pigeonhole
  framing (`exists_smallest_io_of_bounded`) is the intended shape.

## New structural fact (derived, not yet formalized)
**Empty RC ⟹ active rank < poolSize.** An empty right-child entry RC(j) has
rank `c.rank j < poolSize`, and that rank is active: green if absorbed
(∈ ranksAtEmpty ∩ img(α̃)) or red if killed (∈ img(α̂) \ img(α̃)). Hence:
`min(G ∪ R) < poolSize` UNLESS every RC entry is nonempty — the
**all-RC-nonempty regime**, where A ⊆ fresh ranks [poolSize, poolSize+arity)
and hpool (k ≤ poolSize) can genuinely fail. The regime is realizable at a
single step (1-set component, non-accepting sole successor: LC = ∅ red,
domRank = 1 = poolSize; a 2-set variant gives domRank = 2 > poolSize = 1).

## Open math questions for the thesis author (asked, awaiting answers)
1. **Step 4's reading**: "…implying that mᵢ > k" — mᵢ = max cut_k(pᵢ) < k by
   definition. Is mᵢ here the max of the FULL profile, and what exactly is
   the contradiction with "cut_k stable" when rank k is removed?
2. **Fresh dominating ranks**: can min(G ∪ R) be a left-child's fresh rank
   (the regime above) at the k-hits i.o.? If the thesis's step-4 positional
   argument must cover "the set with rank k" being a left-child set, how?
   (Our distinct-fresh-ranks refinement det:1407–1416 makes the rank-k entry
   unique, but hpool still fails in the regime.)
3. **A = ∅ default**: the thesis's kᵢ := |Q|+1 at all-sets-nonempty steps.
   For the min-i.o. selection never to pick the default, we need genuine
   dominating ranks < |Q|+1 i.o. — does the thesis assume/derive
   min(G ∪ R) ≤ |Q| at every A ≠ ∅ step (via question 2), or handle the
   default-hit case otherwise?  (Our model's default is `minD 1 A` — value 1 —
   which is WORSE: A=∅ steps could supply k = 1; we likely must switch to a
   large default, e.g. `max img(α̂) + 1`, or thread |Q| into `prune`.)

## Next grind (independent of the open questions)
- Extraction instance: the all-i bound `domRank_i < B` (B := ms0.poolSize +
  2|Q| + 1; for i ≥ 1 domRank ≤ poolSize + arity ≤ 2|Q| via
  `domRank_le_poolSize_plus_arity` + `poolSize_i = arity_i` — verify the
  poolSize dynamics lemma first) + `obtain ⟨k, ⟨N, hN⟩, hkio⟩ :=
  exists_smallest_io_of_bounded …`.
- (ACT): `∀ v < k, v ∉ G_i ∪ R_i` eventually — from hN + `domRank_le_of_green/red`
  (min A ≤ any active rank). ~15 lines. Feeds nothing yet but documents the
  activity form.
- hk_const → i.o.-hits refactor for k ≥ 2 (hits + h_kill_red + A=∅ dies via
  domRank = 1 ≠ k) — REQUIRES hpool at the hits, i.e. blocked on question 2
  unless the regime kill lands first.

# ============================================================
# WP-D session log 3: the three answers resolved (thesis-aligned)
# ============================================================

## 1. The k-cut is INCLUSIVE-prefix — verified, ours already matches
Thesis det:1397–1398: `cut_k(a₁…a_n) := a₁…a_i`, `i = min({n} ∪ {i | a_i ≥ k})`
— the profile prefix up to AND INCLUDING the first rank ≥ k. Our `kcut`
(Soundness.lean table det:1397–1398; `kcut_append_singleton`) is exactly
`takeWhile (· < k) ++ [first ≥ k]` — identical. So `kcutLast k p` = the
boundary rank (first chain rank ≥ k) when the chain reaches k, else the chain
top; `h_step3_4 : k ≤ kcutLast` = "the chain reaches ≥ k" ✓.
Step 4 now reads cleanly: k not an ancestor of the run's state ⟹ the boundary
is strictly above k ⟹ m_i > k; k removed ⟹ all ranks > k drop by 1 after
merge+normalize ⟹ the new boundary m_i − 1 ≠ m_i ⟹ cuts differ ⟹ contra
stability. RESOLVED — no thesis gap.

## 2. Reread (det:389–429, 1410–1416) — our model is faithful
- LC (accepting) at odd 2i−1 BEFORE RC (non-accepting) at 2i — our layout
  exact ("left comes first").
- Thesis literal: ALL left children share the fresh rank n+1; **det:1410–1416
  then switches the proofs to distinct fresh ranks** ("left child sets all
  get fresh and unused, but already different ranks … normalize only closes
  gaps") — our D6 refinement is thesis-sanctioned verbatim.
- prune = min over the interval from each nonempty to the next (= our
  pruneWalk); G/R/A/k/priority formulas match ours exactly, except our
  A=∅ default (1 vs |Q|+1) and our A=∅ priority branch.
- The all-RC-nonempty regime (min A fresh): the intended killer is step 3's
  dichotomy — at k = fresh n+1 every dense profile rank is ≤ n < k, so the
  cut is the whole profile, and every C1 left visit strictly grows it (the
  new bottom node's dense rank ≤ n enters the inclusive cut) ⟹ contra
  stability.

## 3. Where the A=∅ default's mechanics comes from
|Q|+1 strictly exceeds every rank that can ever appear in a profile (dense
ranks ≤ |Q|). So IF the default ever became the min-i.o. k, the whole profile
sits below k forever and step 3's left-visit growth argument contradicts
stability — the default's safety is a CONSEQUENCE of the step-3 engine, not
an assumption. Our default `minD 1 A` lacks this property (1 ≤ |Q|−1; the
growth argument can't fire) — the root of the k=1 pathology.
**Action: switch the default to |Q|+1 (thread [Fintype Q] into `prune`).**
Ripple: `red_or_A_empty_of_domRank_eq` ("k = 1" disjunct → "k = default"),
`three_le_priority_of_green_red_empty` unchanged (A=∅ priority branch stays),
A=∅ priority value stays 2(max+1)+1.

## Architectural consequence (the hpool/hfrozen crutches)
Thesis steps 1–2 need NO per-step poolSize/frozen hypotheses: step 1 is at
the transition's OWN k_i ("no rank < k_i was red or green" is automatic from
k_i = min A), and step 2 deduces the fixed-k monotonicity because cut_k(p) is
a PREFIX of cut_{k_i}(p) for k ≤ k_i (increasing profiles) and ⪯ passes to
prefixes. Our hmono_step's hpool/hfrozen are artifacts of fixing k per-step.
Two discharge routes:
(a) keep the crutched hmono_step; discharge hpool/hfrozen (needs the regime
    kill first — step-3-style, without k-cuts);
(b) thesis-faithful: prove per-step monotonicity at k_i (reusing hmono_step's
    machinery), then the prefix-lex deduction lemma
    `k ≤ k' → profileLEk k' A B → profileLEk k A B`.
Route (b) dissolves the crutches AND makes the default-switch safe; route
(a) is less refactoring. Decide after measuring how deep hmono_step's
hpool/hfrozen uses go (7 sites, all in the <k-rank sub-arguments).

## Updated next grind
1. Default switch (mechanical, ~10 lemma touchpoints).
2. Prefix-lex lemma `profileLEk` monotone in k (small, self-contained).
3. Extraction instance (the all-i domRank bound B := ms0.poolSize + 2|Q| + 1
   — verify poolSize_i = arity_i for i ≥ 1 first) + (ACT) activity form.
4. Decide (a) vs (b); then the endgame wrapper with k from the extraction
   (k ≥ 2: hits + h_kill_red + A=∅ dies via domRank = default ≠ k).

# ============================================================
# WP-D session log 4: the default switch landed
# ============================================================

## Landed (commit d4b0973) — the A=∅ default is now 2|Q|+1
- `prune` gained `[Fintype Q]`; `domRank := List.minD (2*|Q|+1) A`.
  Every genuine dominating rank is `< poolSize + arity ≤ 2|Q|` (i ≥ 1), so
  A=∅ transitions can never supply the min-i.o. dominating rank, and the
  A=∅ priority branch stays far above 2k.  Thesis-faithful (det:426–427).
- Ripple handled: `List.minD_le_of_mem` generalized over the default (the
  project already had `minD_le_of_mem_gen` — both retained);
  `domRank_le_poolSize_plus_arity` restated as `bound ∨ = default`;
  `priority_ge_2_domRank_minus_1` restricted to off-default domRank
  (at A=∅ the bound is false: 2(2|Q|+1)−1 > 2(max+1)+1 is possible).
- New small lemmas (per the split-big-proofs rule):
  `active_rank_lt_step` (every active rank < poolSize+arity),
  `priority_gt_double_poolSize_of_A_empty` (the A=∅ priority > 2·poolSize —
  the LC(0) rank is always in img(α̂)),
  `domRank_le_poolSize_plus_arity_of_red_ne`,
  `macroStateSeq_poolSize_le_card` (poolSize ≤ |Q| for i ≥ 1 — the
  poolSize-dynamics fact the extraction bound needs).
- `red_or_A_empty_of_domRank_eq` now yields `k = 2|Q|+1`; GOAL-2 restructured:
  the A=∅ case closes via hpool + the priority floor; the `k = 2|Q|+1` edge
  dies against `domRank < 2|Q|+1` (no hkD global fact needed).
- Instancing lesson (recorded): do NOT add `[Fintype Q]` as a section
  `variable` — it leaks into every proof context and shifts `Decidable
  s.Nonempty` synthesis (Fintype-based vs Classical), breaking `show`s.
  Explicit binders on `prune` + the ~40 prune-mentioning declarations only.

## Next grind (in order)
1. **Prefix-lex pair** (the thesis's step-2 deduction, det:1489–1491):
   (a) `kcut_prefix_of_le : k ≤ k' → profile increasing → kcut k p <:+ kcut k' p`
   (the inclusive boundary only moves right);
   (b) `profileLEk` passes to smaller cut-levels: `k ≤ k' → profileLEk k' A B →
   profileLEk k A B` (lex passes to prefixes: same-first-difference case +
   both-are-prefixes-of-cut_{k'}(B) case).  This unlocks route (b) of the
   crutch analysis: per-step monotonicity at the transition's OWN k_i
   (automatic: no rank < k_i is active) implies the fixed-k monotonicity.
2. **Extraction instance**: the all-i bound `domRank_i < ms0.poolSize + 2|Q| + 2`
   (i = 0: domRank ≤ ms0.poolSize + arity; i ≥ 1: ≤ 2|Q| via
   `domRank_le_poolSize_plus_arity` + `macroStateSeq_poolSize_le_card`) +
   `obtain ⟨k, ⟨N, hN⟩, hkio⟩ := exists_smallest_io_of_bounded …`.
3. **(ACT)**: `∀ v < k, v ∉ G_i ∪ R_i` eventually — from hN +
   `domRank_le_of_green`/`domRank_le_of_red` (min A ≤ any active rank).
4. Decide route (a) vs (b) for hmono (after measuring how deep hmono_step's
   hpool/hfrozen uses go — 7 sites, all in the <k sub-arguments); then the
   endgame wrapper with k from the extraction (k ≥ 2 hits: A=∅ dies since
   domRank = 2|Q|+1 ≠ k; k ∈ A; k ∉ red by h_kill_red; k ∈ green).

## kcut_prefix_of_le landed; the (b)-half analysis (next session's opener)
`kcut_prefix_of_le : k ≤ k' → kcut k p <+: kcut k' p` (unconditional) is in.
The remaining half — `profileLEk` passes to smaller levels for INCREASING
profiles — needs: for increasing p, the k-boundary position ≤ the k'-boundary
position and the cut agrees with the profile on the common agreement prefix.
Case split on `profileLT (kcut k' a) (kcut k' b)`:
- equal cuts ⟹ equal k-cuts (the boundaries sit inside the agreement prefix —
  the profiles agree below min-len, and both k-boundaries are ≤ the k'-
  boundary which is < min-len or at the shared end);
- lex-at-j ⟹ both k-cuts extend past j (else the first difference of the
  k-cuts would be < j, contradicting the agreement) ⟹ lex-at-j carries over;
- equal-takes-and-longer ⟹ the shorter k'-cut is a prefix of the longer; the
  k-cuts align inside the agreement prefix ⟹ either equal or the same lex
  relation.  Requires `rankProfile_strictly_increasing` (Pairwise (· < ·) form
  — check its exact shape first) phrased on both profiles.

# ============================================================
# WP-M (explicit goal, per the thesis author): merge-strategy
# parametrization with all three strategies implemented
# ============================================================

## Goal statement
After WP-D closes, the determinization must be **parametrized by a merge
strategy** and come with **all three strategies implemented**:
1. **No merge** — all groups singletons (the Muller–Schupp construction;
   our current `merge = id`).
2. **Safra-style merge** — iteratively merge two neighbouring sets whenever
   the left set's rank is `> k` and the right set's rank is `≥ k` (thesis
   det:1136–1138 comment), to fixpoint.
3. **Maximal allowed merge** — a greedy maximal grouping: every adjacent
   pair permitted by the constraints is merged.

## The stated constraints (det:1125–1133, verbatim role)
A strategy picks, for the pruned pre-slice `(t̃, α̃)` with dominating rank
`k := prune.domRank`, a grouping `I₁, …, I_{n'}` of `{1..ñ}` into adjacent
groups (`min I₁ = 1`, `max I_{n'} = ñ`, `min I_j = max I_{j-1} + 1`) such that:
- **(C1)** `α̃(l) < k → |I_{j(l)}| = 1` — no set of rank `< k` is merged with
  anything (the <k nodes of the Safra/rank tree do not change);
- **(C2)** `α̃(l) = k → max I_{j(l)} = l` — the rank-k set may only absorb
  sets to its LEFT (it is the right end of its group; it is not merged with
  sets outside its subtree).
Result: `Š_i := ⋃_{j ∈ I_i} S̃_j`, `α̌(i) := min_{j ∈ I_i} α̃(j)`.

## Formalization plan
- `MergeGrouping (ps : PruneResult-ish) (k : ℕ) (I : grouping) : Prop` — the
  adjacency + (C1) + (C2) predicate (our ranks are 0-based: `< k` and `= k`
  as in the thesis; note our slice is 0-indexed and LC/RC-ordered).
- `MergeStrategy Q := (pruned pre-slice + k) → grouping` (with the
  well-formedness side conditions), parameterizing `msComponentTransition` /
  `macroTransition` at the single seam (Pipeline ~5344 `let mg := merge …`).
- Re-prove the 4 local identity-collapse obligations under a general
  constraint-satisfying merge: the merged slice's sets stay nonempty (unions
  of nonempty sets) and pairwise disjoint (contiguous groups of an already
  pairwise-disjoint slice); `normalize` then behaves as before.
- Soundness must be re-run with the merge-compatibility used exactly where
  the thesis uses it (det:1485–1490): the k-cut machinery is insensitive to
  merges of sets with rank `> k` / to the left of the rank-k set; C1 + C2 are
  precisely what `h_kill_red`'s positional engine needs.
- The three strategies, each proven to satisfy the constraints:
  `strategy_id` (trivial), `strategy_safra` (the greedy left->right pair
  scan to fixpoint; terminates by the tuple length), `strategy_max`
  (single-pass greedy: extend the current group rightward while the next
  set's rank is `≥ k` and the current group's min rank is `> k`).
- Acceptance/parity downstream (`priority`, ψ-machinery) is merge-oblivious
  (audited earlier): the correctness statement should be stated for an
  ARBITRARY constraint-satisfying strategy.

## Status
Not started — queued behind WP-D (the extraction + endgame wrapper).  The
audit verdict stands: additive change at one seam, zero risk to the existing
0-sorry proof.

## Route-(b) deep analysis (the level-passing lemma; next work package)
Formal target: `profileLEk_mono_level : k ≤ k' → Pairwise (·<·) a →
Pairwise (·<·) b → profileLEk k' a b → profileLEk k a b`
(profileLEk k a b := profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b;
profileLT A B := A.take m < B.take m ∨ (A.take m = B.take m ∧ A.length >
B.length) — LONGER is better on ties).  `kcut_prefix_of_le` (landed) gives
A := kcut k a ⊴ A' := kcut k' a and B ⊴ B'.  Case split on profileLEk k' a b:
- **A' = B'**: the k-boundaries of a and b sit ≤ the k'-boundary, inside the
  agreement prefix of a and b (which extends at least to the k'-boundary) ⟹
  the first-≥k indices coincide and the boundary values agree ⟹ A = B.
- **lex-at-j** (A'.take m < B'.take m, first difference at j): a and b agree
  below j; either both k-boundaries are < j (then the agreement forces
  n_k(a) = n_k(b) with equal boundary values ⟹ A = B) or both are ≥ j
  (then A[j] = a[j] = A'[j] < B'[j] = b[j] = B[j] with agreement below j
  ⟹ A ≺ B at the same j).
- **equal-takes-and-A'-longer**: B' = A'.take m; a and b agree below
  m = len B'; both k-boundaries ≤ min(n'ₐ, n'ᵦ)-ish land inside the
  agreement prefix OR the profiles continue (b all < k' case): A and B are
  both prefixes of A', hence comparable; A ⊊ B is impossible (the agreement
  forces len A ≥ len B); A = B ✓; B ⊊ A ⟹ A longer with equal takes ⟹
  A ≺ B.  (Key sanity check that motivated the case work: at k = k' with
  a = b ++ [x], x ≥ k': A = b ++ [x] ≻-looks-longer — and indeed A ≺ B is
  FALSE there — profileLEk k a b FAILS — correct, since the k'-level
  relation A' ≺ B' also fails; the lemma is only claimed in the ⊆-direction
  k ≤ k'.)
Discovery en route: in the all-RC-nonempty regime (dominating rank = a fresh
rank > poolSize), the k_i-cut of BOTH profiles is the whole profile (dense
ranks < arity ≤ poolSize < k_i), so the regime's per-step monotonicity is the
UNCONDITIONAL profile-worsening statement (thesis det:1460–1462: "regardless
of the current dominating rank k_i, the rank profile cannot get worse during
normalize or step").  This suggests the cleanest route (b) implementation:
prove the unconditional step-level profile-worsening once, then get the
k-cut version at ANY level k ≤ (both profiles' max rank) from it — no
poolSize/frozen crutches anywhere.  The existing 2000-line hmono_step stays
as-is for the k < poolSize regime; the wrapper only needs the unconditional
statement to cover the regime steps.

## WP-D state after c581ca6 — what the wrapper still needs
Landed: `exists_domRank_k` (the det:1441 k-selection: eventual domination +
i.o.-hits, from the boundedness via `exists_smallest_io_of_bounded`) and
`active_below_k_finite` (the (ACT) activity form: below k nothing is green or
red eventually).  The k-selection is fully constructive.

The unconditional endgame wrapper `soundness'` needs, from `exists_domRank_k`:
1. `hk_const` REPLACEMENT: the current `soundness` assumes domRank = k
   eventually (FALSE in general); the wrapper must witness priority = 2k i.o.
   from the i.o.-HITS instead: at a late hit (domRank = k), A = ∅ forces
   domRank = 2|Q|+1 ≠ k, so A ≠ ∅, k = min A ∈ A; k ∈ red is killed by
   h_kill_red (needs the hypotheses below at the hit); so k ∈ green ⟹
   priority = 2k.  GOAL-2 (nothing below 2k i.o.) already only needs the
   eventual hypotheses.
2. `hpool_ge_k` (k ≤ poolSize_i eventually) and `hfrozen` (k ≤ #{r < k}
   eventually): BOTH reduce to `k ≤ arity_i eventually` (poolSize = arity for
   i ≥ 1 via the transition; hfrozen's ≥k-entry count then follows from
   `rc_survives_position_exact` + rank surjectivity + (ACT)).  This is THE
   remaining mathematical piece: the all-RC-nonempty regime
   (min A ≥ poolSize possible) — kill it by the thesis step-3 mechanism (the
   C1 left-visit growth: at a left visit with RC nonempty the LC's dense rank
   < arity_{i+1} enters the k-cut, contradicting stability — our
   `h_step3_4` cannot run there since it presumes k ≤ poolSize), or switch
   the wrapper to route (b) (unconditional profile-worsening + the
   level-passing lemma, both analyzed in the previous log entry).
3. `hk_pos` (1 ≤ k): k = 0 means rank 0 is active i.o. (the rank-0 RC empty
   i.o.).  Either prove impossible (open, likely same visit-machinery as 2)
   or special-case the wrapper (m = 0 needs 0 ∈ G i.o. — from 0 ∈ A i.o. and
   the k=0-kill degenerating).

## Route (b) opener — the level-passing lemma decomposition (Sep 21, scoped)
`profileLEk_mono_level : k <= k' -> Pairwise (<) a -> Pairwise (<) b ->
profileLEk k' a b -> profileLEk k a b` (ProfileTheory, pure List-N).  The
committed `kcut_prefix_of_le` (line 51) gives the cut-prefix relation; the
implementation decomposes into THREE self-contained lemmas, then the
three-case assembly:

- **Lemma A — takeWhile agreement transport**: `a.take j = b.take j` with
  `(a.takeWhile (< k)).length < j` implies the takeWhile blocks are EQUAL.
  Proof (fully specified): the block `a.takeWhile (< k)` is
  `a.take nka` (nka := its length; every entry of the block sits at an
  index < nka < j, so the block sits inside the agreement prefix), hence
  equals `b.take nka` (prefix-of-b of length nka, determined by b);
  `b`'s boundary value at nka (>= k, carried by the agreement) pins nkb <=
  nka (b's takeWhile cannot extend past a >= k value at nka); dually, if
  nkb < nka then b[nkb] >= k sits INSIDE b.take nka = a's block,
  contradicting a's takeWhile semantics; so nka = nkb and the blocks are
  equal.  (Helper first: `takeWhile_eq_take_self` — the take-own-length
  characterization; a prefix of p of length n whose every entry is < k is
  p.takeWhile.)
- **Lemma B — dual transport**: same statement with the roles of a/b
  swapped (or `a.takeWhile.length >= j` handled symmetrically).
- **Main assembly — three cases** on `profileLEk k' a b` (the PLAN case
  work at 3704-3773, verbatim): equal-cuts (both k-boundaries sit <= the
  k'-boundary, inside the agreement prefix — Lemma A/B give A = B),
  lex-at-j (both boundaries < j: A = B by Lemma A/B; both >= j: A[j] =
  a[j] = A'[j] < B'[j] = b[j] = B[j] with agreement below j — carried),
  equal-takes-and-longer (A and B are both prefixes of A' inside the
  agreement prefix; A = B or A longer with equal takes — profileLT).

API notes from the probes: `List.takeWhile_append_dropWhile` (With the
While, `fun x => decide (x < k)` spelling), `List.takeWhile_eq_self_iff`,
`List.dropWhile_eq_nil_iff`, `List.mem_of_mem_take`? (verify),
`List.take_sublist`, `List.takeWhile_imp` = `List.mem_takeWhile_imp`.
The cons-case idiom is the module's own (`kcut_prefix_of_le` at 51-99).

## Route (b): the level-passing lemma — FOUR helpers + Lemma A LANDED (Sep 21)
All in ProfileTheory.lean, each committed green (0 sorry):
- `takeWhile_eq_take_self` (5a8e8a9): the takeWhile block is the take of its
  own length (induction).
- `takeWhile_stop` (5eb6407): the entry at the block's length is not < k
  (the boundary that stopped the block); getElem transports via the
  proof-free ?-form with the value bound as an opaque variable.
- **Lemma A** `takeWhile_eq_of_agree_of_lt` (e6bea3b): a.take j = b.take j
  with nka < j implies the k-blocks are EQUAL (a's block sits inside the
  agreement prefix; b's boundary value pins b's block; three cases —
  nkb < nka splits on the clamp (nka > b.length: b's block is all of b, so
  b.takeWhile = b by takeWhile_eq_self) vs the boundary-in-block
  contradiction; nka < nkb splits on a's boundary vs the take-length
  contra).
- `takeWhile_prefix_of_le` + `takeWhile_length_le_of_le` (5bce9d0): the
  blocks are prefix-monotone in the level.
- `kcut_prefix_of_self` (582da58): **the k-cut is always a prefix of the
  profile** — the below-k block plus the first ≥k entry is exactly the
  profile's own prefix up to that entry; every cut-entry identification
  `kcut k p [i] = p[i]` (i < |cut|) is now immediate (prefix →
  `l₁ = l₂.take |l₁|` via List.take_left + getElem_take).

**The main assembly `profileLEk_mono_level` is now fully de-risked** — the
three cases with ALL pieces in hand:
- Case 1 (kcut k' a = kcut k' b =: C): nka = nkb via Lemma A at j := |C|
  (both orientations; the nka = |C| corner: nk'a = |C| forces tailA' absent
  → the sum gives a.length = nka, symmetric for b).  The k-cuts: takes equal
  via take_take through C; tails both-present (n < |C|: the boundary values
  agree via C's entries) or both-absent (n = |C|: nk' = n = |C| → the sums)
  → A = B.
- Case 2a (lex at j < m): a.take j = b.take j via the prefix-take fact
  (A'.take j = a.take j since A' ⊴ a and j ≤ |A'|); a[j] < b[j] via
  `list_lt_diverge` (module:436) + the prefix-entry identifications; then
  **`kcut_mono_of_common_prefix_lt` (module:479) finishes directly** — the
  agree-below-t/differ-at-t machinery ALREADY EXISTS at the kcut level.
  The degenerate corners (j = nka with the k-tail absent) are excluded by
  j < m ≤ |A'| (A' = a would force |A'| = j, contradicting j < m).
- Case 2b (equal takes, |A'| > |B'|): B' = A'.take |B'|; A and B are both
  prefixes of A', hence comparable; the bad ordering (A ⊊ B) is excluded
  by the length arithmetic (n = a.length with b's k-tail present forces
  |B| = n + 1 > |B'| ≥ |A'| = n — contra).
API notes: `List.take_left : take l₁.length (l₁ ++ l₂) = l₁` (the
prefix-take fact is a 3-line inline: prefix → l₂ = l₁ ++ t → take via
take_append); `List.nil_prefix` takes NO explicit argument;
`List.mem_takeWhile_imp` needs `(p := fun z => decide (z < k))` explicitly
(the higher-order unification picks a wrong constant otherwise); whole-
application getElem rewrites are motive-safe (proof-irrelevance), but a
takeWhile-rewrite inside a goal whose OTHER side's take-length mentions it
needs the rewrite ORDERED FIRST (or conv_rhs).

## Route (b): the equal-cuts case FULLY WORKED OUT (Sep 21, second pass)
Helper 5 `kcut_struct` landed (a285550): `kcut k p = p.take n ++ (match
p.drop n with | [] => [] | h :: _ => [h])` (n = the cut position) — the
uniform transport form.  The append-injection helper is 8 lines (take_left
+ drop_append_eq, both in the module).  The equal-cuts case
`kcut k' a = kcut k' b → kcut k a = kcut k b` reduces to ONE central
argument done DIRECTLY at level k (a level-by-level nka'-equality would
recurse):

**The boundary-value trichotomy (the heart).**  From P(k') as lists:
`take_a ++ Ma = take_b ++ Mb` (Ma/Mb = the match-terms, length ≤ 1 each).
STEP 1 (the common take-part): the cut-length equality gives
nka' + Ma = nkb' + Mb; CASE Ma = Mb → nka' = nkb' → takes equal
(happend_inj) → T := take_a = take_b.  CASE Ma ≠ Mb: WLOG Ma = 1,
Mb = 0 (the other symmetric): the cut equality gives
take_b = take_a ++ [h] with h = a[nk'a] ≥ k' (takeWhile_stop at k';
nk'a < a.length since Ma = 1 means a.drop nk'a ≠ []); h is take_b's
last entry, and take_b = b.takeWhile (·<k') has ALL entries < k' —
CONTRADICTION.  (The Ma = 0/Mb = 1 case is even more direct: take_a =
take_b ++ [h'] with h' ∈ take_a < k' vs h' = b[nk'b] ≥ k'.)
So T is well-defined with |T| = nk'a = nk'b.
STEP 2 (the k-level positions): nka, nkb ≤ nk'a = |T| (monotone + the
bounds); T.take nka = a.take nka (take_take through T = a.take nk'a) and
T.take nkb = b.take nkb.  Trichotomy:
  - nka = nkb → the k-takes equal; the k-matches: both are T's
    match-structure at nka — (match a.drop nka) vs (match b.drop nkb):
    a.drop nka = a.take nk'a.drop nka ++ a.drop nk'a = T.drop nka ++
    a.drop nk'a (the append-split); similarly for b — with the k-tail
    presence determined by nka vs a.length and nkb vs b.length... the
    SUBTLE corner: nka = a.length (a's k-block is all of a) vs nkb <
    b.length: then a's k-cut = a (whole) and T = a (since nka = a.length
    ≥ nk'a → nka = nk'a → T = a.take nk'a = a); b's k-cut =
    T.take nkb ++ [T[nkb]] with T[nkb] = a[nkb] — need this to EQUAL
    a — i.e. a = a.take nkb ++ [a[nkb]] — a's tail after nkb is
    exactly [a[nkb]] — i.e. nkb = a.length - 1 AND a.length = nkb + 1
    — consistent!  Then the k-cuts: a vs a.take nkb ++ [a[nkb]] = a —
    EQUAL ✓ (no contradiction needed — the cuts agree!).  The general
    resolution: the k-matches are determined by T's structure at nka: the
    k-cut of a = T.take nka ++ (match T.drop nka ++ a.drop nk'a...) —
    hmm the cleanest: kcut k a = kcut k (T ++ a.drop nk'a) and the
    k-cut of the APPEND splits at |T| (the takeWhile of the append = T's
    takeWhile (≤ |T|... T is all < k' but not all < k!) ...
  - nka < nkb: T[nka] ≥ k (a's k-boundary, takeWhile_stop at k —
    nka < a.length since nka < nkb ≤ nk'a ≤ a.length) and
    T[nka] = a[nka]; b's side: b[nka] = T[nka] ≥ k — but nka < nkb
    means nka is INSIDE b's below-k block (b.take nkb = T.take nkb ∋
    T[nka]) — T[nka] < k — CONTRADICTION ✓.
  - nka > nkb: symmetric ✓.
STEP 3: with nka = nkb =: n and the k-tail structures matching (the
remaining corners resolve by the same T-argument: the k-matches agree
because both a.drop n and b.drop n start (when nonempty) with T's entry
at n — ≥ k — or are empty together: a.drop n = [] ⟺ n = a.length
⟺ n = nk'a (n ≥ nk'a from nka = a.length... n = nka ≤ nk'a and
n = a.length ≥ nk'a → n = nk'a) ⟺ T = a; b.drop n = [] ⟺ n =
b.length ⟺ nk'b = n (symmetric) ⟺ T = b → a = T = b → everything
equal ✓).
CONCLUSION: the equal-cuts case is ~120 lines with this matrix — all
mechanical, no unknowns.  The lex-case: the k'-lex point j < m ≤ |A'|;
if both k-positions < j: Lemma A gives the k-blocks equal and the
boundaries agree → A = B; if both ≥ j: A'[j] = a[j]... via
kcut_prefix_of_self + the agreement → A ≤-lex B at j via
kcut_mono_of_common_prefix_lt's pre-form (the pre ++ x :: s form needs the
drop-structure: a = a.take j ++ x :: s1 with x = a[j] — from
list_lt_diverge's form); the mixed corners (one position < j ≤ the
other): the < j one has its k-boundary inside the agreement → Lemma A
pins BOTH (the ≥ j one's block extends the agreement... its takeWhile
≥ j means the agreement prefix is all < k on BOTH sides → the other's
block also extends → contradiction with < j) — so the mixed case is
vacuous ✓.

## DISCOVERY (Sep 23): the level-passing lemma ALREADY EXISTED — route (b) was re-deriving it
`profileLEk_mono_level` was landed on **Sep 12** (161b8b3, 92 lines,
UNCONDITIONAL, pure list algebra by induction on `a`) — 132 commits before
the route-(b) push started.  The Sep-21 route-(b) opener (the "Formal
target" note) stated the SAME statement without checking the module.  The
structural route (the takeWhile family + Lemma A + `cut_pos_eq_of_cut_eq` +
`kcut_eq_of_le_of_eq` + `profileLEk_of_lex` + `profileLEk_of_tie`, ~700
lines over ~12 commits) is therefore a SECOND proof of an existing lemma.
Assessment:
- NO code-consumers outside the route itself (verified by grep) — the
  existing induction-proof (2010) is self-contained and green.
- The structural pieces with INDEPENDENT value (keep): `takeOfPrefix`,
  `drop_cons_getElem`, `kcut_struct`, `kcut_prefix_of_self`,
  `takeWhile_stop`, `takeWhile_eq_take_self`, `takeWhile_prefix_of_le`,
  `takeWhile_length_le_of_le` — the profile-structure toolkit; the
  regime kill's step-3 mechanism will likely consume several of them.
- The redundant second proof (the ζ-cleanup deletion candidates):
  `kcut_eq_of_le_of_eq`, `profileLEk_of_lex`, `profileLEk_of_tie`,
  `drop_split_at`, `kcut_mono_at_divergence`, the Lemma-A
  `takeWhile_eq_of_agree_of_lt` IF nothing else consumes it, and
  `cut_pos_eq_of_cut_eq`.  (≈500 lines.)  DECISION PENDING — the user
  may prefer keeping the structural proofs as the more declarative route;
  the induction-proof is shorter and canonical.
- **EXECUTED (Sep 23, commit following): the redundant structural route is
  DELETED** (834 lines: kcut_eq_of_le_of_eq, profileLEk_of_lex,
  profileLEk_of_tie, drop_split_at, kcut_mono_at_divergence,
  cut_pos_eq_of_cut_eq; build green).  KEPT (the toolkit, consumer-free but
  regime-kill candidates): takeOfPrefix, drop_cons_getElem, the takeWhile
  family, kcut_struct, kcut_prefix_of_self, append_inj_of_length_eq, the
  match/drop-nil family, Lemma A (takeWhile_eq_of_agree_of_lt).
- REGIME-KILL SOLVED ON PAPER (Sep 23, thesis det:1513–1522 read directly —
  supersedes the mixed-regime worry below, which was based on misreading the
  dichotomy as rank-vs-k; the ACTUAL dichotomy is on RC_p's EMPTINESS):
  THE KEY LEMMA (unlocks everything): if poolSize < k i.o., then — by
  stability the k-cut is a constant C, and at every poolSize<k step the
  k-cut = the whole profile, so kcutLast C < k, hence m_i < k at EVERY late
  step (not just poolSize<k ones).  Now take any late C1 left visit j
  (ρ(j+1) ∈ LC_p, p = the run's position at j; m_j < k ⟹ the ENTIRE old
  chain is < k, in particular r_p < k).  Dichotomy on RC_p at step j:
  (a) RC_p EMPTY: LC_p absorbs RC_p's rank r_p (the prune consolidation
      — RC_p sits immediately right of LC_p in the pre-slice), so the
      surviving LC entry's consolidated rank r' ≤ r_p < fresh_p ⟹ r' is an
      absorbed EMPTY's rank ⟹ r' ∈ ranksAtEmpty ⟹ GREEN (this is exactly
      the already-proven `consolidated_lt_original_in_ranksAtEmpty` route;
      the identity code's hpool use only ruled OUT this branch) ⟹ domRank
      ≤ r' < k ⟹ contra E1.  ROOM-FREE.
  (b) RC_p NONEMPTY: LC_p absorbs nothing ⟹ its consolidated rank = fresh_p
      exactly.  Sub-dichotomy on RC_p's OWN consolidation:
      (b1) RC_p's consolidated rank r'' < r_p (absorbed a smaller empty)
           ⟹ r'' = that empty's rank ⟹ GREEN, r'' ≤ r_p < k ⟹ contra E1.
      (b2) r'' = r_p exactly: hpsi_parent applies (rank r_p < k — and the
           whole chain is < k) ⟹ parent is preserved through the transition
           ⟹ RC_p's new chain = [r_p] ++ ψ(p's old parent-chain) = the old
           profile C (ranks < k are preserved identically by normalize) ⟹
           the new profile = D :: C with D := dense(fresh_p) the new head
           ⟹ the new k-cut = D :: C ≠ C (D < k: takeWhile keeps it; D ≥ k:
           kcutLast = D ≥ k ≠ kcutLast C < k) ⟹ contra stability.  ROOM-FREE.
  THE FORMAL PIECES ALL EXIST: `consolidated_lt_original_in_ranksAtEmpty`
  (the (a)/(b1) green route), `hpsi_parent` (the (b2) chain transport),
  `rankProfile_kcutLast_lt_of_rank_lt` (m_i < k from the slot rank),
  `profile_stabilizes` (the constant C), `domRank_le_of_green` (E1 contra).
  TO BUILD: the walkUp-tail transport lemma (RC_p's new walkUp = r_p ::
  ψ-walkUp(parent p), by induction on hpsi_parent — moderate), the
  consolidation-dichotomy at RC_p (r'' < r_p ∨ r'' = r_p — from the
  pruneWalk min-spec), and the assembly (~300-500 lines est.).
  CONSEQUENCE: after the regime kill, hpool_ge_k is a THEOREM (contrapositive)
  and hfrozen follows via frozen_of_arity_ge ⟹ `soundness'` is unconditional.

- REGIME-KILL SCOPING (Sep 23, against the actual machinery): [SUPERSEDED by
  the solved-on-paper note above — the mixed-regime subtlety was an artifact
  of misreading the dichotomy; kept for the record] the crutch
  consumers are exactly `step3_4_combined` (hpool + hfrozen at its r ≥ k
  branch via `normalize_dense_rank_ge_of_frozen`) and the k-never-red
  engine's poolSize = k disjunct.  The regime kill must show: poolSize ≥ k
  eventually (then hfrozen follows from `frozen_of_arity_ge`).  The
  step-3 growth argument has a MIXED-REGIME SUBTLETY the PLAN's earlier
  notes missed: left-child visits are i.o. and poolSize < k steps are i.o.,
  but they need not COINCIDE.  At a visit step j with poolSize_{j+1} ≥ k,
  the new bottom's dense rank (= arity_{j+1} - 1) may be ≥ k, so the k-cut
  of the longer profile need not strictly grow — no contradiction there.
  The argument that DOES work: in the regime, at every poolSize < k step j,
  kcutLast k (profileAt j) < k (`rankProfile_kcutLast_lt_of_rank_lt` — the
  run slot's rank < arity ≤ poolSize < k), so by stability the FULL profile
  equals the constant k-cut C at those steps; the C1 visit at a late
  poolSize<k step j (visits i.o. AND poolSize<k i.o. — pick the visit at
  such a step, both are infinite but must be made to intersect: take the
  visit sequence and the poolSize<k sequence, intersect via... OPEN — the
  candidate fix: the profile is NON-DECREASING in full length along the
  run (chain only grows at left visits, preserved at right visits/merges),
  so once full-length stabilizes at a poolSize<k step, every LATER step has
  the same full length; a later left visit strictly grows it — and the
  grown bottom's dense rank < k needs poolSize_{j+1} ≤ k — STILL OPEN at
  mixed steps; fallback: prove poolSize < k i.o. ∧ poolSize ≥ k i.o. is
  impossible (the arity is non-increasing?? — NO, prune can only shrink,
  merge can only shrink or keep: arity_{i+1} ≤ arity_i + arity_i = 2·arity_i
  — arity can GROW at left-child steps).  NEXT SESSION: decide between
  (i) the full-length monotonicity route, (ii) an explicit
  'poolSize < k eventually' case-split hypothesis on soundness' (weak,
  discharges per-engine), (iii) re-read thesis det:1513–1522 for how the
  mixed regime is actually excluded there.
- THE ACTUAL remaining mathematical piece (what route (b) SHOULD have
  targeted): the all-RC-nonempty regime kill via the thesis step-3 mechanism
  (the C1 left-visit growth: at a late left visit with RC nonempty the LC's
  dense rank enters the k-cut, contradicting the k-cut stability) — the
  2010-level-passing lemma is ALREADY the step-2 ingredient it needs.
- REGIME-KILL IMPLEMENTATION ROUTE RESOLVED (Sep 25, post hpsi_rankProfile_eq
  1d6a503).  The claimer subtlety from the scoping note DISSOLVES: the C1
  visit position is only the leftmost CLAIMER p ≤ pos_j (run_succ_in_step_entry),
  but the dichotomy runs on RC(pos_j) — the RUN'S OWN position's right child —
  whose rank r* = c_j.rank pos_j is < k UNCONDITIONALLY at a late visit
  (m_j < k ⟹ the whole old chain < k, and r* is its last element):
  (a) RC(pos_j) EMPTY: the step entry ⟨RC(pos_j), r*⟩ has rank r* < k ≤ domRank
      (E1 at the late step) — `nonempty_of_rank_lt_domRank` is IMMEDIATE
      contradiction.  One line.  (This absorbs the old case (a) AND the
      claimer-left case's green route — no ranksAtEmpty dance needed.)
  (b) RC(pos_j) NONEMPTY: `rc_survives_position_exact` gives the surviving
      slot u_rc with EXACT pruned rank r*; ψ(pos_j) = u_rc (set-uniqueness);
      the run's new slot is the LC(p)-survivor u_lc (p ≤ pos_j the claimer;
      ρ(j+1) ∈ LC(p) since the RC case is excluded by acceptance); then
      u_lc ≤ u_rc by `prune_slice_slot_eq_filter_count` (the filter-count is
      monotone in the step index: 2p ≤ 2·pos_j + 1) and u_lc ≠ u_rc (slot
      sets disjoint at ρ(j+1): LC(p) ∋ ρ(j+1), RC(pos_j) ∌ ρ(j+1)) — so
      u_lc < u_rc; `rp_idx` in comp_{j+1} gives
      profileLT (profileAt (j+1)) (rankProfile comp_{j+1} u_rc); the u_rc
      profile = profileAt j by `hpsi_rankProfile_eq` AT pos_j (the
      just-landed transport: hchain from m_j < k via mem_reverse, h_val from
      `macroStateSeq_rank_surjective` + `rc_survives_position_exact`, h_inj
      from the hmono_step nodup pattern); stability at j + both profiles
      all-< k (kcut_eq_self_of_kcutLast_lt on BOTH sides) force
      profileAt (j+1) = profileAt j — profileLT_irrefl CONTRA.
  KEY LEMMA (m_i < k at EVERY late step, no claimer needed): pick j₀ ≥ i₀
  with poolSize_{j₀} < k (i.o. by contraposition); the run's slot rank at j₀
  < poolSize_{j₀} < k (Fin.isLt) gives kcutLast k (profileAt j₀) < k via
  `rankProfile_kcutLast_lt_of_rank_lt`; the k-cut is CONSTANT for i ≥ i₀
  (hstable i : profileEqk = kcut-equality, chained both directions);
  `kcutLast_eq_of_profileEqk` transports the < k to every late step.
  LANDING PLAN (3 green commits): (1) private `regkill_hval` (the h_val
  supplier: surjectivity at j ≥ 1 + rc_survives_position_exact + mem_map);
  (2) private `regkill_m_lt_k` (the key lemma, taking hstable + hdomrank);
  (3) `poolSize_ge_k_eventually` (by_contra + the dichotomy; hypotheses:
  haccept/hinit/htrans + the ms0 bijection pair h_inj0/hsurj0 + eventual
  hdomrank_ge_k).  Then hfrozen via `frozen_of_arity_ge`, then the
  unconditional `soundness'` wrapper.

## σ-MIGRATION: the mechanical half LANDED (Sep 22, 4 commits)
### σ-DEEP-HALF PROGRESS (Sep 25-26) — k_never_redσ is the LAST big piece
Landed this stretch (all green, in commit order): `merged_frozen_of_pruned`
(M4.2, dc376b1), `run_succ_in_step_entryσ` +
`accepting_run_visits_leftChild_inf_treeσ` (dc376b1),
`step3_4_r_ge_k_contradictionσ` (the merged-slot crux, dc376b1),
`step3_4_combinedσ` (69c5d05), `MergeSpec.grpMax_eq_of_injective` +
`arity_doubles_of_red_emptyσ` (cc9a176 — the PLAN's arity-doubling worry
RESOLVED: under red=∅ the merge is forced trivial, C1 singletons only),
`red_ne_empty_ioσ` (a9dd3c1), and the identity-side extraction
`k_never_red` (015010e — the 1453-line h_kill_red_gen have-block is now a
standalone lemma with explicit hypotheses: hstable/hdom_ev/hpool_ev at i₀,
hfrozen_ev at i₀-1 (the N₃+1≤i₀ trick), hi₀_pos, hk0).
THE REMAINING JOB: `k_never_redσ` — the scripted mirror of `k_never_red`
(macroStateSeq→σ, profileAt→σ, run_containment→σ, run_succ_in_step_entry→σ,
macroStateSeq_rank_surj_succ→macroStateSeqσ_rank_density) is DRAFTED but
RED at 11 sites (the mirror was reverted to keep the tree green; re-run
/tmp-style mirror script from the committed k_never_red).  Site map:
- 2 mechanical: the deep-indented `unfold profileAt rankProfileOf` (10/12-space
  variants) → `unfold profileAtσ rankProfileOf`.
- 9 GENUINE merged-slot-transport sites — the identity engine's
  "pruned slot = next component slot" definitional identity
  (arity_{i+1} = |normalize (prune ...)| by rfl) breaks at σ
  (arity = |normalize (mergeSlice ...)|): the α̃<k death-lemma block
  (⟨n, hn_arr⟩ reinterpretation + the `simp only [macroStateSeq]` rfl-dance),
  the `show profileAtσ ... = rankProfile ...` pattern sites, and the
  ρ(i+1)-slot set-transport simp blocks.  FIX PATTERN (per the crux):
  reinterpret the pruned slot n as the MERGED slot
  `⟨mergeSlotOf SPEC ⟨n, hn⟩, _⟩`, transport the set via
  `mem_mergedEntry_s` (ρ(i+1) ∈ the group's union since the pruned entry is
  in the group), the rank via `mergedEntry_rank_mem`/`mergedEntry_ge_of_members_ge`
  (e*'s rank > k forces the whole group > k? NO — only e*'s own entry; the
  group inf could be smaller — the death lemma needs the group's rank ≤ e*'s:
  `mergedEntry_rank_le` via the inf), and re-run `kcutLast_lt_of_survivor_rank_lt`
  on the merged slice.  The k<poolSize case's positional machinery
  (j₀ < p / the absorber / the ψ-transport at the merged slot) mirrors
  step3_4_r_ge_k_contradictionσ's pattern.
  PROGRESS (Sep 26, later): the σ death-lemma
  `kcutLast_lt_of_merged_survivor_rank_ltσ` (95c5aa0) and the two transport
  helpers `comp_sets_of_pruned_slotσ` / `comp_rank_le_of_pruned_slotσ`
  (eced002) are LANDED.  The mirror re-run with them: the α̃<k death-lemma
  branch is DONE (idxOf_unique Fin-eq + ▸-transport + rfl-close), leaving
  9 sites ALL in the k<poolSize case's positional machinery.
  THE TRANSFORMATION RULE for that case (the next session's job): the
  identity proof treats pos_i1 as a PRUNED-slice index throughout (h_arity
  definitional, hsame n_s = pos_i1, h_alpha rfl, h_drop's missing-k at the
  pruned slice); at σ pos_i1 is a MERGED slot.  Rule: keep the pruned-level
  analysis VERBATIM but with pos_i1 → n_s (the pruned slot of e_s, the
  survivor of e*'s set — canonical because e_s ∋ ρ(i+1) and e_s.s = e_star.s);
  hsame/h_alpha DISAPPEAR (n_s is already the pruned slot); the comp-level
  facts translate via the helpers:
    - comp_{i+1}.rank pos_i1 ≤ pruned[n_s].r  (comp_rank_le_of_pruned_slotσ
      at n_s + the idxOf_unique Fin-eq transport),
    - the −1 fact: comp rank ≤ pruned[n_s].r − 1 needs k < M[u_s].r — the
      GROUP-INF argument: every member of e_s's group has rank > k (members
      with rank < k are C1 singletons hence equal n_s whose rank > k; rank-k
      members don't exist since k ∈ red ⟹ k ∉ img(α̂)), and the merged rank
      is the group inf = some member's rank (mergedEntry_rank_mem) ⟹ > k;
      then normalize_dense_rank_le_of_missing on the MERGED slice M (with
      hM_inj from mergeSlice_ranks_nodup and k ∉ M.map ·.r since merged
      ranks are member ranks) gives dense(M)[u_s] ≤ M[u_s].r − 1 ≤ e_s.r − 1.
    - h_at_i1/h_idx_i1/h_fact3/h_meq are UNCHANGED (pos_i1 at the comp level
      is correct at σ; h_at_i1's rw + rfl already green in the mirror).
  EXECUTION NOTES (Sep 26, from the in-session mirror attempt): the Fact-(2σ)
  replacement block is DRAFTED (/tmp/opencode/factblock_new.txt — group-inf
  hgrp_gt + hk_lt_merged + the comp_sets/comp_rank transports + hMk + hMdrop
  + h_dropσ) and survives its own gauntlet down to the DOWNSTREAM consumers:
  after the block, the old code still references h_arity / hlen_n / h_drop /
  h_rho_pruned / h_alpha_gt / hsets_i1 / hsame (the ~6676+ sites) — those
  consumers need the SAME pos_i1 → n_s rewrite (their pruned-level sites take
  n_s directly: hn_s/hn_s_eq give the set/rank identifications for free), and
  the comp-level rank sites take h_dropσ.  The 5 `simp only [macroStateSeq]`
  rfl-blocks (hrank_c/hrank_z/hrank_v×2 + 1) dissolve via the same
  comp-rank-at-the-merged-slot rfl-chain (macroTransition_rank_eq_r + the
  transSliceM-get rfl) — OR via comp_rank_le_of_pruned_slotσ when only ≤ is
  consumed.  GOTCHAS hit in-session: the merged-Fin literals must NOT carry
  an outer `: ℕ` ascription (⟨u, hib⟩) — the rank application's domain
  infers it; normalize_dense_rank_le_of_missing's hi is the MERGED-slice
  bound (mergeSlotOf .isLt), not the normalize-length; lt_k_single's
  threshold is domRank (hlt'.trans (Nat.lt_of_lt_of_eq ... hdom_eq.symm)),
  called as lt_k_single i' hlt' ⟨n_s, hn_s⟩ hig.symm with hsingle :
  ↑⟨n_s⟩ = ↑i' so the Fin-eq is Fin.ext hsingle : ⟨n_s⟩ = i' — subst THAT
  direction.  EST: ~30 remaining touch points (all downstream-of-Fact-2σ).
  SESSION Sep 27 (2nd): the FULL σ assembly is BUILT and 90% GREEN in the
  working tree: mirror + 5 unfolds + death branch(+rfl) + the patched
  Fact-2σ block (ALL its fixes landed: trans-chains not rw across the
  Fin-type-arg wall — hB needs BOTH sides : ℕ-ascribed; hMdrop's hi :=
  (mergeSlotOf ...).isLt and hr := hME_r; mergedEntry_rank_mem's equation
  is (mergedEntry j).r = ps[i].r; h_hat_not consumes k ∈ PRUNED.map via
  rw [← hkey]) + the downstream rewrite (hn_n merged-form, h_drop' DELETED,
  hrank_c = the hnormbnd/h1c/h2c/h3c rfl-chain, h_case2 at n_s with the
  NEW hPpos-positivity-have — the identity's positivity came from
  h_alpha_gt living in context!, h_res → h_resσ (hres1/hres2: the
  merged-slot z-analysis: merged-frozen bridge for (2σ), the C1-singleton
  merged-rank-survival for (3σ), the group-member provenance (4σ), and
  the (8σ) kill = mono + C1-strict on grp), h_res3-tail + case-1 with
  hrle''/hv''_ord + h_resσ-calls.  GOTCHA THAT COST A RECOVERY: find()-
  anchors without σ-names on line 1 hit the IDENTITY block first —
  always offset from 'lemma k_never_redσ'; the identity was corrupted
  once and rebuilt from git-HEAD (pre + HEAD-identity + σ + tail).
  RESIDUAL ~6 clusters, ALL Fin-form details in h_resσ — the complete
  fix-list is in /tmp/opencode/RESIDUAL.md (KEY: have-bound Fin fvars
  are OPAQUE — never bridge through them; omega-atom merges via
  type-ascribed restatements; the hkey hget needs the Fin-index
  annotation).  k_never_redσ is GREEN (committed): the residual Fin-form fixes that
  landed — hkey direction-flip (rw [← hi''r] chain) + h_hat_not via
  rw [hkey] at hk_mem; hchain via the hB explicit-(↑…:ℕ)-RHS (the coe
  is a REAL term from macroTransition_rank_eq_r's ascribed conclusion,
  not an ascription); hMdrop's bound := (mergeSlotOf …).isLt; h_case2
  needs the σ-h_alpha_gt := hgrp_gt ⟨n_s, hn_s⟩ rfl (the identity had
  it ambient!); h_arity_ge via macroStateSeqσ_poolSize_eq_arity (the
  hdom_ev i'-instantiation was INVALID — only i'+1 ≥ i₀ holds);
  mergedEntry_rank_mem's obtain dies on dependent-elim (the
  mergedEntry-unfold) — inline the lemma's own sInf-proof with a ℕ-
  friendly set (watch the binder-shadowing the time-index i!); the
  (4σ)-jZ/hMeq have-block-subst trick; lt_k_single's threshold is the
  DOMRANK (Nat.lt_of_lt_of_le … hdom_i) and its conclusion needs an
  ascribed restatement (have hsing2 : (n_v:ℕ) = (n':ℕ) := hsing) for
  omega; the h_res-residue (the identity's (1)-(8) body) was DEAD
  TEXT after the σ-(8σ)-kill — deleted down to the case-3 comment.
  poolSize_ge_k_eventuallyσ: the scripted mirror is DRAFTED (regkill_hvalσ
  + regkill_m_lt_kσ + the theorem, ~480 lines — the rename-map landed with
  only 3+2 residual sites) and REVERTED to keep the tree green at be5ff47.
  The mirror is ~90% mechanical; the ONLY genuine remaining piece is the
  (b)-case's RC-transport: at σ the next component's index space is the
  MERGED slice, so u_lc/u_rc (pruned slots) must map to their merged slots
  (mergeSlotOf), and the hpsi_rankProfile_eq transport does NOT survive
  verbatim — it needs a NEW σ-lemma hpsi_rankProfile_eqσ (the <k-chain
  members are C1-singletons, hence their merged-slot ranks equal their own
  ranks, so the chain transport holds at σ) plus the merged-slot order
  u_lcσ < u_rcσ (mono + C1-singleton of u_rc, the (8σ) pattern) and the
  σ-arity bridges (h_arity1/hne_j: rfl + normalize_length-omega; the
  hpos_j gives the NORMALIZED positivity, the MergeSpec needs the PRUNED
  one).  After that: soundnessσ (the scripted mirror of soundness' minus
  the crutch derivation — hpool_ge_kσ := poolSize_ge_k_eventuallyσ,
  hfrozenσ := frozen_of_arity_ge at σ), then the ζ-phase zombie cleanup
  (delete the identity copies once the σ-theorems are the consumed ones).
  FINAL EXECUTION ROUND (Sep 26, latest): the full mirror + death branch +
  Fact-2σ block assembled and driven down to ~4 error clusters before the
  session budget ran out; the residual fixes are exactly the two recorded
  gotchas PLUS: mergeSlice_getElem's Fin bound is grpMax+1-shaped (pass
  ⟨idx, by rw [mergeSlice_length]; omega⟩ — the mem_iff_getElem index on the
  MAP needs List.length_map first), hMk's hne_k needs the rw-at-hmem' form
  (rw [h] at hmem'; exact h_hat_not hmem' — h_hat_not : k ∉ img takes the
  RANK=k membership), h_rho_pruned_ns closes with h_rho_star (the rw chain
  lands on e_star.s), and the Fact-2σ prelude needs the e_s obtain +
  h_rho_e_s + the pos_i1 obtain RESTORED (the factblock replacement ate
  them — keep them above the n_s hoist).  NEXT SESSION: re-run the mirror
  pipeline (mirror_killred.py + unfolds + branch_new + factblock_new + the
  fix stack above), then the ~30 downstream touch points, then soundnessσ.
  Then `soundnessσ` = the scripted mirror of
  `soundness` (its body now calls k_never_red → k_never_redσ; the crutch
  derivation at σ: hpool via poolSize_ge_k_eventuallyσ — WHICH ALSO NEEDS
  mirror: regkill_hvalσ/regkill_m_lt_kσ/poolSize_ge_k_eventuallyσ, same
  merged-slot pattern at the (b)-case — plus hfrozen via frozen_of_arity_geσ
  + macroStateSeqσ_poolSize_eq_arity).

## σ-MIGRATION: the mechanical half LANDED (Sep 22, 4 commits)
The six engine-fact σ-restatements are IN — the k-selection layer, the
stabilization layer and the per-transition layer are now fully
σ-general (all first-build green):
1. `hmono_lemmaσ` — the thin wrapper over `hmono_stepσ` (D3 ground).
2. `exists_domRank_kσ` — the k-extraction over `macroStateSeqσ`; the bound
   is engine-agnostic (`domRank_le_poolSize_plus_arity` +
   `macroStateSeqσ_poolSize_le_card`).
3. `active_below_k_finiteσ` — engine-agnostic verbatim transport (only
   `domRank_le_of_green/red` + the eventual domination).
4. `frozen_of_arity_geσ` — substitutes `macroStateSeqσ_rank_density` for
   the identity rank-surjectivity; the survivor extraction
   (`rc_survives_position_exact`) and the nodup counting are engine-agnostic.
5. `profileAt_hboundedσ` — swaps `run_containmentσ` in and consumes
   `macroStateSeqσ_poolSize_le_card` directly (SIMPLER than the identity's
   succ-rfl dance).
6. `profileAt_stabilizesσ` — the thin wrapper over the abstract
   `profile_stabilizes` (which was already sequence-parametric).
Also reusable at σ with NO restatement: `soundness_conclusion` (abstract in
the priority sequence), `profile_stabilizes`, `kcut_*`, `profileLT/LEk`.

THE DEEP HALF (NOT mechanical — the remaining migration mass):
- `step3_4_combinedσ` (the mᵢ ≥ k + k-never-red engines over the
  σ-sequence): the ingredients are now all σ-available ((ACT)σ = 3,
  the stability σ = 1+6, the ψ-package = the hψσ-family), but the assembly
  is real proof work (the identity body is the ~2k-step engine).
- **`red_ne_empty_ioσ` is FALSE by the identity's route**: the proof kills
  the red-∅-eventually scenario via arity DOUBLING (no deaths ⟹ all
  2·arity entries survive the prune).  At σ a coalescing merge SHRINKS the
  arity even with red = ∅ — the doubling route is dead.  Whether red ≠ ∅
  i.o. holds at σ at all is open (the merge may absorb dying slots without
  a red entry surviving).
- Consequence for `hk_le_card` (k ≤ 2|Q|, used to exclude the default
  2|Q|+1 at the hits): the identity route (a red≠∅ step gives a real
  domRank ≤ 2|Q|) has NO σ-form yet.  Alternatives to scope: (i) at a hit
  with a REAL domRank, k ≤ poolSize + arity ≤ 2|Q| directly — the problem
  is only all-hits-default (k = 2|Q|+1, A = ∅ at every hit); (ii) whether
  all-hits-default is σ-possible needs the σ-dynamics analysis (the run
  state is always alive — `run_containmentσ` — but its slot need not be
  green/red); (iii) worst case: take `k ≤ 2|Q|` (or the non-default regime)
  as an explicit σ-soundness hypothesis, discharged per-engine (the
  identity discharges it via red_ne_empty_io; max-collapse needs its own).
- This DISCOVERY STRENGTHENS the ζ-order's (5a)-first rationale: the
  regime analysis shapes the σ-soundness's hypothesis set, so finishing
  route (b) (the level-passing lemma + the regime kill at the identity
  engine) BEFORE `soundnessσ`'s assembly remains the right order.  The six
  landed restatements are hypothesis-shape-stable (they only restate the
  k-selection/stabilization inputs), so nothing is wasted.

## Route (b) steps 4+5 LANDED + step 7 (the lex-case) state (Sep 22)
STEP 4+5 DONE: `kcut_eq_of_le_of_eq` committed (a8dd758) — the equal-cuts
case complete.  The pieces that landed: drop_split_at, the hlt/hgt
branches (the ?-level congrArg transports + takeWhile_stop), htake (the
take_take + min_eq_left calc), hdropA/hdropB, hinj2, hemptyA, the
hheads' both branches (the nka<nk'a one via the if_pos-form hTne +
hcentA/hcentB/hstep2; the nka=nk'a one via hTdropA/hTdropB + nil_append
+ hinj2's singleton-heads via simp), hmatchA (the none-vs-some
contradictions via simp), the final rw (htake BEFORE heqk — the order
matters; the hmatch'-have with the POST-heqk form).

STEP 7 (the lex-case) drafted ~200 lines, NOT landed (reverted — the
index-proof friction).  The draft (/tmp/step6.txt, all pieces
probe-verified individually):
- `takeOfPrefix (p a) (j) (h : p <+: a) (hj : j ≤ |p|) : a.take j =
  p.take j` — the IsPrefix-obtain gives `p ++ s = a` (FLIPPED!) so the
  rw is `← hs` not `hs`.
- `drop_cons_getElem (a) (i) (h : i < |a|) : a.drop i = a[i] :: a.drop
  (i+1)` — the hne-have FIRST, then `List.exists_cons_of_ne_nil hne`
  (NOT a by-block — the ?m-metavar disease); the hq-route via
  `List.getElem?_drop` (PROOF-FREE: `(a.drop i)[j]? = a[i+j]?`) +
  `congrArg (fun n => a[n]?) (i+0=i)` + `getElem?_eq_getElem (i < |a|)`
  — NOT getElem_drop (its h is implicit; the h6-rewrite at hget causes
  motive disease); the h3 (s = a.drop (i+1)) via `rw [List.drop_drop,
  hc]; simp`.
- `kcut_mono_at_divergence (k) (a b) (j) (hjA : j < |a|) (hjB : j < |b|)
  (hstructA : a = a.take j ++ a[j] :: a.drop (j+1)) (hstructB : b =
  a.take j ++ b[j] :: b.drop (j+1)) (hlt : a[j] < b[j])` — the
  hstructB's pre is the A-side's take (SHARED — else the ← hstructB
  rw misses); the hres-construction needs the entries as explicit haves
  (`a[j]'hjA`) and the rw's SEPARATE (`rw [← hstructA] at hres; rw
  [← hstructB] at hres`).
- `profileLEk_of_profileLT_lex` — the rcases hplt FIRST (the Or's
  .1-projection fails on the let-form), then list_lt_diverge (the
  hlen-omega), hlenA/hlenB (omega after length_take — min_eq_right's
  arg-order: the length_take's min is `min n l.length`), hjm, the
  hTA/hTB/hDA/hDB/hDA'/hDB' (drop_split_at), hagree (the takeOfPrefix
  chain — the prefix-arg is `kcut_prefix_of_self k' a`, NOT
  kcut_prefix_of_le which gives `kcut k a <+: kcut k' a`), the
  hxA/hyB-entries via hposA/hposB (the `0 < ((kcut k' a).take m).drop
  j).length` — the hlenA in the omega's context) + hcentA/hcentB (the
  FORWARD hDA + getElem?_append + if_pos hposA), the hpentA/hpentB
  (the getElem_take's h is IMPLICIT: `@List.getElem_take ℕ (kcut k'
  a) (j+1) j (by rw [List.length_take]; omega)`; the hlen-haves give
  `j < |kcut k' a|`), hltAB (the `Nat.lt_of_lt_of_eq
  (Nat.lt_of_eq_of_lt hxA.symm hlt) hyB` after the ← hpentA/←
  hpentB-rewrites), hstructA/hstructB (the calc's hdropA-transport +
  hDA'/hDB').
REMAINING FRICTION: the getElem-index-proofs' omega-needs (`j < |kcut
k' a|` must be IN the omega's context via the hlen-haves BEFORE the
@-applications); the takeOfPrefix's hj (j+1 ≤ |kcut k' a| — the
hlen-have in scope).  NEXT SESSION: re-apply the draft + fix the
remaining index-proofs (~2-3 build-cycles), then the both-≥-j case is
DONE (kcut_mono_at_divergence finishes directly); the both-< case
(nka,nkb < j): the k-blocks equal via Lemma A + the boundary-values
agree (a[nka] = b[nka] via the agreement-takes) → the cuts equal; the
mixed corners: vacuous (the agreement prefix all-<k forces both
takeWhile blocks past j).

## [SUPERSEDED — landed in a8dd758; kept as the idiom/branch-structure record] Route (b) step 4+5 in-flight state (Sep 21, reverted to c991268 — next session's opener)
`kcut_eq_of_le_of_eq` (STEP 2: kcut k' a = kcut k' b → kcut k a = kcut k b)
is ~90% assembled.  GREEN pieces (in the reverted drafts, re-derivable):
- hpos (STEP 1's conclusion) + the set-atoms + the cut-structures (the
  `rw [hnka']; exact kcut_struct k' a`-idiom).
- hlenA/hlenB (the take-lengths = the cut positions) + hinj (the
  append-injection via `rw [hlenA, hlenB, hpos']`) + hT (the common
  take-part) + hle1/hle2/hle_a/hle_b/hle_a'/hle_b' (the six bounds) +
  hks_a/hks_b (the k-cut structures).
- The hlt branch (nka < nkb) FULLY GREEN: hTval via the ?-level transport
  (`congrArg (fun l => l[nka]?) hT` + the some-decode — the getElem-notation
  inside congrArg's motive CANNOT be elaborated (l is a metavar); the
  ?-level transport avoids all index-proofs) + hblt via the htwb-bridge +
  hstop.  The hgt branch mirrors it (also green in the drafts).
- htake (the nka=nkb branch) GREEN: the 3-step calc (hstep1: take_take +
  min_eq_left hle1; middle: `congrArg (fun l => l.take nka) hT` — no
  index-proofs; hstep3: heqk + take_take + min_eq_left hle2).  CALC STEPS
  MUST NOT have `by`-blocks spanning lines (the := by + next-line rw
  parse-breaks); pre-build each step as a named have.
- hdropA/hdropB GREEN via the standalone `drop_split_at` helper (a.drop n =
  (a.take m).drop n ++ a.drop m for n ≤ m ≤ |a|; proof: `conv_lhs => rw
  [hsplit]; exact h1` with h1 : `(X ++ Y).drop n = X.drop n ++ Y` via
  `List.drop_append` + the length-clamp have + `List.drop_zero` — NOT
  drop_append_eq (that's take-length-only)).
- hinj2 (the k'-tails agree) + hemptyA (the k'-drops' emptiness agrees —
  else hinj2 is [] = [h] — false).
- The nka=nkb branch's hheads (the k-drop heads agree): ~90% done.  The
  structure: by_cases hTlt : nka < nk'a — (a) both heads are T's entry at
  nka (the hcent3-transport: `congrArg (fun l => l[nka]?) hT` + decode via
  getElem?_eq_getElem + hlenA'/hlenB' + the some-inj — then the
  getElem_take-symm closes); (b) nka = nk'a — the T-tails are empty
  (hTdropA/B via drop_eq_nil_of_le + the min-clamps; the b-side needs
  heqk INSIDE the min-clamp's omega-context: `rw [List.length_take,
  Nat.min_eq_left hle_b']; omega` with heqk in scope) — then the heads
  are a.drop nk'a's and b.drop nk'b's — agreeing by hinj2's
  singleton-heads (the hcA'/hcB'-rw + some-inj).
- The hmatch assembly: the match-terms agree (the heads + the emptiness)
  → `rw [hmatch]` closes.
THE REMAINING GAP: the hheads-block's rw-chain keeps slipping — the
`rw [hdropA, hdropB, getElem?_append, getElem?_append]`-chain produces
cascades (the hdropA-rw hits the a-side, the hdropB-rw the b-side, then
the append-rws — but the error-contexts showed cross-side take-atoms).
NEXT SESSION: write hheads as a 2-step calc with hstep-haves (each
`rw [hdropX]` in its OWN have, pre-built), then the if_pos/if_neg
branches INSIDE each step's by-block (never across the calc's :=), then
hmatch, then `rw [hmatch]`.  After kcut_eq_of_le_of_eq lands:
profileLEk_mono_level = the disjunction (the equal-cuts half + the
lex-half via kcut_mono_of_common_prefix_lt — both fully specified).

## Landed: the hfrozen reduction (frozen_of_arity_ge)
`k ≤ arity_i ∧ k ≤ domRank_i ⟹ k ≤ #{slice entries with r < k}` — via rank
surjectivity + `rc_survives_position_exact` + nodup counting (no (ACT) needed).
With `poolSize = arity` (i ≥ 1) factored out, BOTH crutch hypotheses
(hpool, hfrozen) now reduce to the single statement **k ≤ arity_i eventually**
— i.e., the all-RC-nonempty regime kill (or route (b)) is the LAST
mathematical piece before the unconditional wrapper.

## Landed: hk_const → hk_hits (the theorem is now extraction-shaped)
`soundness`'s k-hypotheses are now EXACTLY what `exists_domRank_k` supplies:
`hdomrank_ge_k` (eventual domination) + `hk_hits` (domRank = k infinitely
often — det:1441's min-i.o. selection).  The false-in-general `hk_const`
(domRank = k eventually) is GONE.  Machinery changes:
- the k-never-red engine is generalized over i (`h_kill_red_gen : ∀ i ≥ i₀,
  domRank_i = k → k ∈ red_i → False`, hoisted to the proof's top level — the
  ~1400-line engine body untouched, only the scaffolding moved);
- `hgreen` runs on the hits: at a late hit, A = ∅ forces domRank = 2|Q|+1 ≠
  k (k ≤ 2|Q| derived at a red≠∅ step via `domRank_le_poolSize_plus_arity_of_red_ne`),
  so A ≠ ∅ and k = min A ∈ A; k ∈ red dies by `h_kill_red_gen`; k ∈ green
  gives priority = 2k.
The wrapper `soundness'` is now: `exists_domRank_k` + the discharge of
`hpool_ge_k` / `hfrozen` / `hk_pos` — all three reducing to `k ≤ arity_i
eventually` (hfrozen: `frozen_of_arity_ge`; hpool: poolSize = arity) plus the
k=0 degenerate case.  The regime kill (or route (b)) is the single remaining
mathematical piece.

## Session log: the regime kill and hk_pos — refined analysis (no landing yet)
**The regime is single-step consistent with (ACT).** At a late regime step
(poolSize < k): all RCs nonempty (component ranks < k are inactive ⟹ they
survive and never mark empties); the only possible empties are LC(p) with
p ≥ k − poolSize (their ranks ≥ k are the active ones); every block's
consolidation min is the held entry's own rank when the held is an RC or a
low LC (the trailing empties' ranks are all ≥ k > the held's), so no <k rank
is ever green or red — (ACT) is maintained.  Conclusion: the kill REQUIRES
the dynamics (k-cut stability / the visits), i.e. the unconditional per-step
monotonicity (thesis step 1 at k_i, or route (b)) — there is no elementary
single-step contradiction.  Note the coincidence trap: regime steps and C1
visits are both i.o. but need not coincide; the thesis's step-3 dichotomy
works at ANY late visit because the "k-cut grows" case needs only
dense(LC) < k, which in the regime holds since the k_i-cut there is the
whole profile (dominating rank > every profile rank).

**hk_pos / the k = 0 case — one discovery, one open route.**
- Discovery: 0 CAN be red — the empties BEFORE the first nonempty entry
  contribute their ranks to `ranksAtEmpty` only (the walk resets `trailing`
  at the first nonempty), so if the rank-0 entry is empty AND every entry
  left of it is empty, then 0 ∈ R (priority 1 steps).  The earlier claim
  "0 is never red" is FALSE.
- Open route: k = 0 means 0 ∈ A i.o.  If 0 ∈ G i.o., priority 0 = 2k occurs
  i.o. and the k=0 case closes trivially (Even 0, GOAL-2 vacuous).  If 0 ∈ R
  i.o. with 0 ∈ G only finitely, the theorem's own conclusion forces 0 ∈ G
  i.o.; the proof must derive it from the rank-0 position's role in the run's
  chain (the rank-0 position is on every maximal parent-chain or is a root —
  check `parent`'s structure for the dense-rank components) plus the C1
  visits.  Formalizing "0 ∈ G i.o. or the k=0 regime is impossible" is the
  remaining k=0 work; the engine's `hk0`-usages (kcutLast_eq_mem) need a k=0
  variant or the case must be discharged before entering the engine.

## Landed: poolSize_ge_k_eventuallyσ + hpsiσ_rankProfile_eq (Sep 27, bb1bc4d)
The regime kill at σ is GREEN.  The (b)-case RC-transport went through the
ψσ-FAMILY, not hand-rolled mergeSlotOf-bridges: the NEW chain-transport
lemma `hpsiσ_rankProfile_eq` (Hpsi.lean — the fuel-induction mirror of
`hpsi_rankProfile_eq` with `hpsiσ_parent` + the hrkσ-rank-preservation via
`mergeSlice_get_of_lt_k`'s C1-singleton entry-identity + the merged-density
`hMval` from the pruned h_val-supplier).  The (b)-case pattern: `hcanon`
(the canonical rc_survives_position-witness = the obtained u_rc slot, via
prune_slice_set_injective), `hprof1 := hpsiσ_rankProfile_eq … hval hchain`
(regkill_hvalσ's curried supplier matches the lemma's h_val-shape),
`hultσ` := the merged-slot order (hψσ_val-rewrite + mono + the C1-singleton
lt_k_single at the DOMRANK-threshold + Nat.le_antisymm + the have-ascription
`hsingle' : (u_lc:ℕ) = hsurv.choose := hsingle` for omega's coe-of-literal
vs raw-atom wall), `hmem_lc` (mem_mergedEntry_s + the Fin-literal↔ℕ
getElem rfl-bridge), hidx_lc/h_at_j1 in the merged-slot forms, then
rp_idx + profileLT_irrefl.  GOTCHAS: lt_k_single's threshold is the domRank
(Nat.lt_of_lt_of_le … hdom_j); mergeSlice_getElem's hj needs the
MERGED-length bound (mergeSlice_length-omega), NOT mergeSlotOf_lt_grpMax;
the ⟨⟩-literal-index needs the Fin-ascription; Nat.le_antisymm (not
Le.antisym).  NEXT: soundnessσ (the scripted mirror of soundness' minus
the crutch derivation — hpool_ge_kσ := poolSize_ge_k_eventuallyσ, hfrozenσ
:= frozen_of_arity_ge at σ), then the ζ-phase zombie cleanup.

## LANDED: soundnessσ + soundnessσ' — the σ-migration deep half COMPLETE (Sep 27)
The scripted mirror of the identity `soundness` (the full priority-analysis,
~250 lines) landed with only THREE fix-ups beyond the rename-map:
step3_4_combinedσ, red_ne_empty_ioσ, and a `set_option maxHeartbeats
1000000 in` (the whnf-timeout on the big elaboration).  The final assembly
`soundnessσ'` (the crutch discharge at σ) compiled GREEN FIRST TRY:
hpool_ge_kσ := poolSize_ge_k_eventuallyσ (NO h_inj0/hsurj0 — the σ-density
supersedes the initial bijection), hfrozenσ := frozen_of_arity_geσ (already
landed), then `exact soundnessσ …`.  THE σ-GENERAL PIPELINE IS NOW FULLY
PROVEN: profile monotonicity (hmono_stepσ) → stabilization → step3+4
(step3_4_combinedσ) → the regime kill (poolSize_ge_k_eventuallyσ) → the
k-never-red engine (k_never_redσ) → the priority analysis (soundnessσ) →
the unconditional theorem (soundnessσ').  REMAINING: the ζ-phase zombie
cleanup (delete/skip the identity copies once the consumers are re-pointed,
dedupe, 0 warnings) and the congruence bridge (macroStateSeqσ at the
identity strategy = macroStateSeq) if the identity theorems are to be
DERIVED rather than deleted.

## ζ-PHASE LANDED (Sep 27): the congruence-by-redefinition + the zombie cleanup
THE ARCHITECTURAL ENDGAME: `macroStateSeq` and the four identity theorems are
now DERIVED, not duplicated.  `macroStateSeq := macroStateSeqσ` at
`identityMergeStrategy` (the redefinition IS the WP-M M4 congruence bridge —
no dependent-type equality proofs needed; every transport is defeq), and
`k_never_red`/`poolSize_ge_k_eventually`/`soundness` are ONE-LINE
instantiations of their σ-twins at the identity strategy (`exact
k_never_redσ nba (identityMergeStrategy Q) …`); `soundness'` keeps its
short frozen-derivation body re-pointed at the σ-lemmas.  The identity-suite
zombies are DELETED (~2400 lines of duplicated proofs + ~350 of dead
helpers): the hpsi-family, step_profile_mono, hmono_step/_lemma,
step3_4_combined, red_ne_empty_io, regkill_hval/_m_lt_k, the rank-surj
suite, profileAt_hbounded/stabilizes, run_succ_in_step_entry,
arity_doubles_of_red_empty, step3_4_r_ge_k_contradiction,
kcutLast_lt_of_survivor_rank_lt, comp_rank_le_of_pruned_slotσ,
profileLEk_snoc_of_ascending, run_transition_position, macroStateSeq_quiet
_of_rank_ge.  The two reproved-via-σ survivors: run_containment,
frozen_of_arity_ge (+ macroStateSeq_poolSize_eq_arity/le_card as one-liners).
KEPT: the four identity theorems (the WP-C packaging deliverables),
macroStateSeq_succ/acceptingRun_start (API), the k=0-staging facts
(active_below_k_finite/σ, exists_domRank_k/σ — the remaining k=0 work's
machinery).  Soundness.lean: 8573 → ~5750 lines (−2800 net this phase).
REMAINING (the true tail): the Examples.lean sorries (2) and the k=0 case.

## The k=0 case — the precise remaining obligation (Sep 27, scoped)
`soundnessσ'/soundnessσ` take `hk_pos : 1 ≤ k`; the deliverable-level
assembly (take k := the smallest i.o. dominating rank) needs the k=0 branch.
At k=0 the machinery DEGENERATES rather than breaks: kcut 0 = ∅ for every
profile (so profileEqk is vacuous — stabilization is free), hfrozen/hpool
hold trivially, and the engine's "all-< k chain" is EMPTY (regkill's premise
fails — the k=0 case is structurally different, not an engine instance).
The obligation: at infinitely many domRank=0 hits, priority = 0 i.o., i.e.
0 ∈ green at i.o.-many hits (then m=0: Even 0 ✓, no m' < 0 ✓).  Mechanism
sketch: at a hit, domRank = 0 = min(img α̂) — the rank-0 position is ACTIVE;
its group/set must be shown green i.o. (the rank-0 position is on every
maximal parent-chain or is a root — the C1 left-child visits + the run's
containment should force the rank-0 slot's set to absorb the run's state
i.o.).  The staging facts exist (active_below_k_finite/σ, exists_domRank_k/σ,
both currently unreferenced).  The engine's hk0-restriction stays (kcutLast
_eq_mem needs 0 < k); the k=0 branch is discharged BEFORE entering the
engine, as its own ~80-line lemma.

## The k=0 case — CORRECTED ANALYSIS (Sep 27, final session; the old sketch was WRONG)
The old sketch ("0 = min A ∈ A, hence 0 ∈ green i.o.") is FALSE: 0 ∈ A can
hold via 0 ∈ R (red) with 0 ∉ green.  The corrected structural map (all
verified against the defs):
STRUCTURE: left children carry FRESH ranks `poolSize + n` (step's D6), right
children INHERIT `c.rank n`; poolSize ≥ 1 ⟹ fresh ranks ≥ 1 ⟹ the step
slice's ONLY rank-0 entry is R(j₀) (index 2j₀+1), the right child of the
rank-0 position j₀ (which exists: component ranks are distinct in [0, arity)).
Consolidation mechanics (pruneWalk): a nonempty entry is held and emitted
with rank min(own :: trailing); empty entries' ranks join `trailing` AND
`ranksAtEmpty` AND `imgAlphaHat`; the trailing accumulated BEFORE the FIRST
nonempty entry is DISCARDED (reset at the hold).  Hence:
- 0 ∈ imgAlphaHat ALWAYS (R(j₀)'s rank is recorded either way);
- 0 ∈ imgAlphaTilde ⟺ some nonempty entry exists at index ≤ 2j₀+1;
- 0 ∈ ranksAtEmpty ⟺ R(j₀) is empty;
- 0 ∈ green ⟺ both.
HIT DECOMPOSITION (domRank = 0 at i ≥ 1; A ≠ ∅ automatic since 0 ≠ default):
- Case A: R(j₀) empty ∧ some nonempty at index ≤ 2j₀+1 → 0 ∈ green →
  priority = 2·0 = 0 (EVEN — the m = 0 witness).  ✓
- Case B: R(j₀) nonempty → 0 ∈ imgAlphaTilde ∧ 0 ∉ ranksAtEmpty → 0 ∉ A →
  domRank ≥ 1: NOT a hit.  ✓
- Case C (THE BAD CASE): R(j₀) empty ∧ ALL entries at indices ≤ 2j₀+1 empty
  ⟺ L(j), R(j) = ∅ for every j ≤ j₀ (positions 0..j₀ all DEAD — no
  successors) → 0 ∈ red, 0 ∉ green → priority = 2·max 1 0 − 1 = 1 (odd).
At a case-C step the run's position satisfies pos_i > j₀ (positions ≤ j₀
have no successors, but ρ(i) must have ρ(i+1)); S_j ≠ ∅ for all j (component
sets nonempty) yet all of 0..j₀ die at i+1.
THE REMAINING OBLIGATION (exact): case C cannot hold at ALL i.o.-many hits
(if it did, priority = 1 i.o. with no even-0 witness — the DPA would reject,
contradicting the theorem; so the kill exists).  Kill candidates, in order
of promise: (1) the dead-position dynamics — at case C the survivors are
children of positions > j₀ only, ALL consolidated ranks are ≥ 1 (children of
>j₀: inherited ≥ 1, fresh ≥ poolSize ≥ 1; the leading trailing is discarded),
so the next rank-0 position j₀' is a >j₀-derived survivor — iterate toward an
arity/position-descent contra; (2) the C1 left-visit structure (the
accepting visits land in L(q), q > j₀, fresh ranks) + the profile transport;
(3) the rank-0 position's provenance (j₀ = a right-child-derived
min-consolidated survivor at i−1, via the fresh>inherited rank split) plus
the case-C deadness as a two-step contra.  The formal scaffolding to build
first: the case-A/C lemma (domRank = 0 → 0 ∈ green ∨ (L/R empty on 0..j₀))
from the pruneWalk mechanics (~100 lines), then the kill.

## LANDED: the k=0 case DISSOLVED — hk_pos/hk0 were artifacts; the engine is uniform in k (Sep 28)
The planned ~80-line case-A/C lemma (with the dead-position descent kill) is
NOT needed.  Discovery: our k=0 IS the thesis's k=1 (0-based vs 1-based
ranks; the shift preserves every comparison, cut, green/red, and parity), and
the thesis handles k=1 with NO special case — its step-4 engine is uniform.
The Sep-27 verdict "structurally different, not an engine instance" rested on
a misreading: it claimed "kcut 0 = ∅ for every profile", but the actual
`kcut` def gives `kcut 0 p = [head p]` for nonempty p (takeWhile (· < 0) = [],
first-≥0 element = head) — profileEqk at k=0 is head-equality, NOT vacuous,
and the engine's argument goes through.  Audit: `hmono_stepσ`,
`profile_stabilizes`, `step3_4_combinedσ`, `poolSize_ge_k_eventuallyσ` were
ALREADY proven for all k (no k ≥ 1 premises); the only blockers were
`k_never_redσ`'s `hk0 : ¬ k = 0` (2 internal sites) and the `hk_pos : 1 ≤ k`
hypotheses on the four soundness theorems — pure artifacts of porting the
thesis's definitional k ≥ 1 into hypotheses.  Both hk0 sites were the SAME
artifact: `kcutLast k [] = 0` (the empty-profile edge) — but the profiles
here (`rankProfile` of a run-state position) are never empty
(`rankProfile_nonempty`, RankTree).  Repairs landed (full build green, 0
errors, 0 sorries):
- `kcutLast_eq_mem` (ProfileTheory): `hk : k ≠ 0` → `hp : p ≠ []` — TRUE for
  ALL k (stronger, thesis-uniform); sole caller updated.
- `k_never_redσ`/`k_never_red`: `hk0` DROPPED; site 1 uses the repaired
  `kcutLast_eq_mem` with `rankProfile_nonempty`; site 2 (the k-cut's
  getLast?-none case) uses `kcut_ne_nil_of_ne_nil` (already existed).
- `soundnessσ`/`soundnessσ'`/`soundness`/`soundness'`: `hk_pos` DROPPED from
  all four signatures (the internal `hk0 := by omega` deleted; the k=0
  omega-branches in the priority analysis close from `hne` alone).
CONSEQUENCE: `soundnessσ'`/`soundness'` are unconditional in `k` — the
deliverable-level assembly (take k := the smallest i.o. dominating rank via
`exists_domRank_kσ`) needs NO k=0 case split.  The remaining tail is only the
Examples.lean sorries (2).

## LANDED: THE TWIN PURGE — one general form, strategies pluggable (Sep 28)
The identity twins (one-line `identityMergeStrategy` instantiations of the
σ-theorems, kept in ζ-phase as "WP-C packaging deliverables") are DELETED —
WP-C's packaging will instantiate the σ-theorems at ITS chosen strategy
directly; a pre-built identity wrapper adds nothing (−364 lines;
Soundness.lean 5763 → 5399).  Deleted: `macroStateSeq` (def) +
`macroStateSeq_succ` + `macroStateSeq_poolSize_eq_arity`/`_le_card` +
`run_containment` + `profileAt` (def) + `exists_domRank_k` +
`active_below_k_finite` + `frozen_of_arity_ge` + `k_never_red` + `soundness`
+ `poolSize_ge_k_eventually` + `soundness'` — ALL were one-line
σ-instantiations consumed only by each other (verified by consumer audit:
every remaining textual occurrence is a docstring mention or σ-side).
THE ARCHITECTURE NOW: exactly ONE soundness suite, stated over an ARBITRARY
`σs : MergeStrategy Q` — `macroStateSeqσ` (def) → `run_containmentσ` →
`profileAtσ` → `hmono_stepσ` → `step3_4_combinedσ` → `k_never_redσ` →
`poolSize_ge_k_eventuallyσ` → `soundnessσ` → `nba_to_dpaσ`.  The prime is
GONE: the crutched-`soundnessσ`/unconditional-`soundnessσ'` split collapsed
into one `soundnessσ` (crutches discharged inside: the regime kill supplies
the pool bound, `frozen_of_arity_geσ` converts it) with hypotheses exactly
the thesis's (k, eventual domRank ≥ k, i.o.-hits), and the k-free deliverable
wrapper `nba_to_dpaσ` (det:1441's `exists_domRank_kσ` extraction + `soundnessσ`
— the caller supplies ONLY nba/σs/w/haccept/ms0/hinit/htrans) is LANDED.
The three strategies are pluggable by type: `identityMergeStrategy`
(Muller–Schupp, Pipeline) and `maxCollapseStrategy` (M5.2) instantiate
`nba_to_dpaσ`/`soundnessσ` as-is; the Safra strategy (M5.1, not yet landed)
will too.  SOUNDNESS IS DONE — the engine-level lem:nba_to_dpa content is
unconditional.  REMAINING: the Examples.lean bridge gap (2, noncomputability
— cosmetic), then WP-E (completeness, the last substantial mathematics) and
WP-C packaging.
