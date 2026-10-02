# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's PhD
thesis *"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).

**Current state (Oct 1 2026):** `lake build` green, **0 errors, 0 sorries**,
no axioms. **SOUNDNESS AND COMPLETENESS ARE BOTH DONE — the full
determinization theorem holds:**

- `nba_to_dpaσ` (`lem:nba_to_dpa`, det:1423–1537, k-free): NBA acceptance
  ⟹ DPA acceptance (the caller supplies only
  `nba / σs / w / haccept / ms0 / hinit / htrans`; `k` is extracted
  internally and the room bounds come from the regime kill).
- `determinizeE_complete` (`lem:dpa_to_nba`, det:1916): DPA acceptance ⟹
  NBA acceptance, via E0 `exists_rank_witness` → `regime_of_witness`
  (`green_lt_poolSize` + `arity_succ_gt_of` + the frozen count) → E3
  `exists_accepting_run` (checkpoint DAG + König).
- `determinizeE_accepts_iff`: the automaton-level equivalence
  `L(determinizeE nba) = L(nba)` (with `determinizeE_accepts`).
- E1/E2: the run-DAG, `goodpieces` (the interval/checkpoint argument),
  `unmarked_length_bound`, `left_no_entry`/`right_no_entry`.

The whole soundness suite is stated over an ARBITRARY `σs : MergeStrategy Q`
— identity, max-collapse and Safra plug in by type. Workflow rules in
`AGENTS.md`.

## The soundness suite (what exists, one general form)

```
macroStateSeqσ → run_containmentσ → profileAtσ → hmono_stepσ
→ step3_4_combinedσ → k_never_redσ → poolSize_ge_k_eventuallyσ
→ soundnessσ → nba_to_dpaσ
```

- `macroStateSeqσ nba σs ms0 w htrans` — the construction sequence: each
  step is `step → prune → mergeSlice σs → normalize → preSliceToComponent`.
- `soundnessσ` — hypotheses exactly the thesis's (`k`, eventual
  `domRank ≥ k`, i.o.-hits); conclusion: the smallest i.o. priority is even.
- `nba_to_dpaσ` — k-free wrapper (det:1441 extraction + `soundnessσ`).
- Strategy-pluggable: `identityMergeStrategy` (Muller–Schupp), 
  `maxCollapseStrategy` (M5.2) instantiate as-is.
- Engine uniformity (Sep 28): `kcutLast_eq_mem` takes the PROFILE's
  nonemptiness (`p ≠ []`), not `k ≠ 0` — true for all k; `hk_pos`/`hk0`
  were porting artifacts of the thesis's definitional 1-based `k ≥ 1`.
  The Sep-27 "kcut 0 = ∅" reading was wrong: `kcut 0 p = [head p]` for
  nonempty p.

## What's NOT done — next-step work packages

- **WP-R (refactor, IN PROGRESS).** Two hygiene tasks before building more:
  1. **Split Pipeline.lean (7683 lines) — DONE.** Now five modules (no
     statement changes, pure moves; 242 decls in, 242 decls out, 0 warnings):
     `Pipeline.lean` (969: minD, PreEntry/PreSlice, reducedSucc, step,
     prune/pruneWalk), `MergeTheory.lean` (869: MergeSpec/mergedEntry/
     mergeSlice/slot map/identity/max-collapse), `Normalize.lean` (2582:
     normalize + dense-rank theory + the σ-seam rank/count bridges),
     `PruneFacts.lean` (2737: prune survival/absorption, non-emptiness,
     order, G-phase helpers, seam floors + the relocated
     `prune_slice_pairwise_disjoint`/`prune_slice_set_injective`),
     `ComponentOf.lean` (606: preSliceToComponent/msComponentTransition/
     transSliceM/initial state/priority parity).  Downstream files
     (Hpsi/Soundness/StepCtx/Examples/root) import all five.
  2. **Decompose `k_never_redσ` (was 1927 lines; now 1515 after blocks 1–6).**
     Hypothesis-based blocks, mirroring the M4.4c pattern.  **DONE:**
     - block 1: the survivor floor `h_gt` → `k_never_red_survivor_gt`
       (`h34`, `h_not_mem`, `e_star`, `h_rho_star` → `∀ e' ∈ prune-slice,
       e'.s = e_star.s → k < e'.r`; 78-line body → 7-line call);
     - block 2: the RC-case rank constraint → `k_never_red_rc_rank`
       (`e_star.s = RC(p) → k < rank p`; via ψ-exactness / rank injectivity);
     - block 3: the absorber contradiction → `k_never_red_absorb`
       (component-level `(c, x)` signature; the between-empties case);
       and the positional split → `k_never_red_pos_split`
       (component-level; `j₀ < p ∨ ∃ nonempty strictly between`);
     - block 4a: the merged-group floor → `k_never_red_grp_gt`
       (component-level: every member of `e_star`'s group carries rank
       `> k`, via C1 `lt_k_single` + the survivor floor);
     - block 4b: `k_never_red_merged_missing` (component-level:
       `k ∉ img(mergeSlice)`, via `mergedEntry_rank_mem`).
     - block 4c: Fact (2σ) the dense-rerank drop → `k_never_red_dropσ`
       (sequence-level, 172 lines incl. statement; bundle: `hne`,
       `n_s`/`hn_s`, `hu_s_lt`, `hu_s_val`, `hk_lt_merged`, `hM_inj`
       (the ℕ-indexed injectivity form, NOT Function.Injective on Fin),
       `hMk`, `pos_i1`, `hfin_eq` (orientation: `⟨merged-slot, hu_s_lt⟩ =
       pos_i1`); conclusion `rank pos_i1 ≤ pr[n_s].r − 1`).
     GOTCHAS hit: extracted lemmas need their stack order fixed
     (absorb before pos_split); `getElem`-hypothesis lemmas must take the
     bound proofs as explicit params (`hp2`/`hp21`); in-proof replacements
     must keep 6-space indent; docstrings must stay adjacent to their decls;
     a lemma mentioning a binder in its type needs that binder first
     (`e_star` before `h_gt`); block-4's `h_gt` is the *e_star* floor;
     `_hinit`'s type references the accepting-run hypothesis — keep the
     `_haccept`/`_hinit` names consistent inside the type; check whether a
     carried hypothesis is the Fin-form or the ℕ-indexed form
     (`ranks_injective_of_map_nodup` is ℕ-indexed).
     - block 5: `h_fact3` simplified to `kcutLast_le_of_forall_le` +
       the EXISTING `rankProfile_elems_le` (no new RankTree lemma needed —
       check for existing generic lemmas before adding!); `h_meq` stays
       inline (2 lines);
     - block 6: the landing engine → `k_never_red_landing` (68 lines;
       bundle `h_at_i1`/`h_fact3`/`h_meq`/`pos_i1`; conclusion: any node
       right of `pos_i1` with rank `< mᵢ` lands a `< k` chain node
       `z ≤ v'`).
     - block 7-partial: the case-3 descend helper extracted as the GENERIC
       slice lemma `exists_max_nonempty_le` (a nonempty slot strictly
       between `lo` and `k₀` admits a maximal one; descending induction);
       `h_res`'s inline frozen-surjectivity replaced by the existing
       `pruned_ranks_dense_of_lt_k`.  Also identified: `h_res3`'s bundle
       is {B, n_s, e_star, hne_star, hn_s, e_s, hn_s_eq, he_s_s,
       hB_slot_lt, hB_r, h_res (the recursive 17-line type)} — extractable
       but net-zero in lines (isolation value only; the body recursively
       invokes h_res at the smaller witness).
     REMAINING blocks (extract in order):
     (7) the rank-provenance endgame + the residual kill `h_res`
     (the big one, 763-line body; its explicit ∀-statement is the
     extraction boundary; 33 enclosing fvars used, statically identified:
     pos_i, pos_i1, n_s/hn_s/hn_s_eq, he_s_s, hne_star, h_hat_not,
     hlen_step, h_pr_nodup, hne, h_arityσ, hM_inj, hu_s_val, hfin_eq, hMk,
     h_dist, h_at, h_at_i1, h_fact3, h_meq, h_land_lt_k, h_mi_prof, B,
     hB_rank, hB_slot_lt, hB_r, hn_n, hrank_c, hpool_le, hklt, h_gt?).
     **The `extract_goal` technique (tried TWICE, Sep 28 — two blocking
     caveats):** Mathlib's `extract_goal` prints the goal with the FULL
     local context as a telescope using local names.  (1) The printed
     statement elides deep subterms (`⋯`): 6 spots with
     `pp.maxSteps 10000000 / pp.deepTerms true`, 17 with `pp.all true`
     (the elided spots are proof terms only — patchable from the source).
     (2) WORSE: delaboration can CHANGE SEMANTICS — a coercion-heavy
     hypothesis (`hrank_c`-style: `↑rank = (normalize …)[…].r`, whose
     true type is a `Fin poolSize` equality) is printed in a
     not-equivalent coerced form (the tactic's documented caveat), and
     the `⟨…, hu_s_lt⟩` ascriptions FAIL because `macroStateSeqσ (i+1)`
     does not reduce definitionally (`i + 1` is not `Nat.succ i`), so
     the arity-form bound ≠ the normalize-length-form bound without an
     explicit `rw [h_arityσ]`.  The full 60-hyp transcription was
     attempted and REVERTED (2 statement type errors, 12K-char line).
     CONCLUSION: transcribe the statement from the SOURCE (not from
     extract_goal output), using the source's own type ascriptions;
     or split the residual along its internal numbered seams
     ((0)/(1)/(2σ)/(3σ)/(4σ)/(5σ)/(6σ)/(7)/(7')/(8σ)), each with an
     explicit 1–10-line statement.  (h_res3 and hdesc are already
     extracted; the remaining tail is the hRCB split + the residual
     core.)
     (8) the mᵢ-entry case split (the final `by_cases hRCB`; consumes
     h_res + h_dropσ).
     One block per build/commit cycle; enclosing fvars discovered
     statically (collect `have`/`obtain`/`set` bindings before the block
     and grep the body).  GOTCHA: extracted lemmas whose types mention the
     accepting-run/init binders must reference the UNDERSCORED names
     (`profileAtσ nba σs w _haccept ms0 _hinit htrans`) consistently.
     GOTCHA: check for EXISTING generic lemmas before adding (h_fact3
     needed none — `rankProfile_elems_le` + `kcutLast_le_of_forall_le`
     sufficed).
  Also: the 4 `maxHeartbeats` pragmas (elaboration cost only) — revisit
  after the extraction.
- **WP-EX (executable construction).** **MILESTONE 1 LANDED (Sep 28):**
  `LeanNbadet/Determinize/Exec.lean` — the executable refinement over
  `Finset Q`: `EEntry/ESlice/EComponent`, `imageE/leftUnionE/reducedSuccE/
  leftChildE/rightChildE/stepE/pruneWalkE/pruneE/normalizeE/mergeSliceE/
  transitionE`, with the rank bookkeeping copied verbatim from the abstract
  defs.  `#eval` runs the thesis example through the whole transition, and
  three `decide`-proved theorems (`ex_step`, `ex_prune`, `ex_transition`)
  validate it against the hand-trace: SET sequence verbatim, consolidated
  ranks = thesis minus 1 (0-based), normalized component (sets AND dense
  ranks) verbatim, priority `2 = 2·1` (thesis `4 = 2·2`).  KEY DESIGN
  FINDING (why a mirror, not a retrofit): `Set Q` is an opaque predicate;
  `prune`'s `[dec : ∀ s : Set Q, Decidable s.Nonempty]` interface has NO
  computable inhabitant (finiteness of Q does not make arbitrary predicates
  decidable) — the data must carry its decidability, hence the Finset layer.
  **BRIDGE PROGRESS (staged, Exec.lean):** the connector is
  `toPre : EEntry Q → PreEntry Q` (Finset coe, rank unchanged).
  - stage 1 DONE: `normalize_bridge : (normalizeE ps).map toPre =
    normalize (ps.map toPre)` (via `mapIdx_map_toPre` + the
    filter-length-preservation lemmas; no decidability involvement).
  - stage 2 set-op bridges DONE: `coe_imageE` (under the relation
    correspondence `q' ∈ δ q x ↔ nba.Tr q x q'`), the
    `ComponentCorr` bundle (arity/sets/ranks), `coe_leftUnionE`,
    `coe_reducedSuccE`.
  - stage 2 DONE: `coe_leftChildE`/`coe_rightChildE` (under
    `↑F = nba.accept`) and **`step_bridge`** (the flatMap/arity-cast
    correspondence: `List.map_flatMap` + `List.flatMap_congr` + `dif_pos`
    + the per-entry `congrArg₂` transport).
  - stage 3 DONE: **`pruneWalk_bridge`** (for ANY abstract decidability
    instance — every `Decidable` decides its proposition correctly, so the
    branch choices agree; the tests link by `Finset.coe_nonempty`; the
    unfolding needs `rw [.eq_def]` + `dsimp only` for the match iota, and
    `Option.map toPre held` cased first) and **`prune_bridge`** (projected
    walk equalities + the representation-independent signal arithmetic;
    abstract `green`/`red` are `Set ℕ` — the coercion is a set
    comprehension).
  - stage 4 DONE: `mergeSlice_bridge` (identity merge via
    `mergeSlice_identity`) and **`transition_bridge`** — the full
    executable transition computes
    `normalize (mergeSlice (prune (step …)))` with the same priority;
    the dependent-spec rewrite needed `mergeSlice_identity` on both
    sides BEFORE the slice rewrite (non-dependent position).
  THE WP-EX CORE IS COMPLETE: the Finset mirror provably computes the
  abstract pipeline end-to-end for one transition.
  - stage 5 DONE: the WORD RUNNER — `normalizeE_rank_lt_length(_fin)` (the
    rank-in-range invariant), `componentOfE` (mirror of
    `preSliceToComponent`), `nextSliceE` (carrying the invariant as a
    subtype value — no defeq games), and **`runE`**.  Demo: the thesis
    example runs 4 steps, reaching its fixed point after step 1 with
    priority 2 each step; **`ex_run : (runE …) = [2,2,2,2]` proved by
    `decide`** (and hand-verified: the fixed point's domRank = 1,
    priority = 2·1, even i.o.).
  - stage 6 DONE: **the NBA→DPA packaging.** `succImage`/`acceptE` (the
    relation and accepting set as finite data, with `mem_succImage`/
    `coe_acceptE`), the state space `DState` (normalized slices with the
    density invariant; DecidableEq), `dtr`/`dprio`,
    **`determinizeE : (nba) → DPA (DState Q) Symbol** (tr/prio computable,
    start slice explicit), `initialSlice`, the BFS driver **`reach`**, and
    **`determinize_spec`** (the DPA's priority = the abstract `prune`'s
    priority and its slice = `normalize (mergeSlice (prune (step …)))`,
    by `transition_bridge`).  Demo: the example as a real `NA.Buchi`
    (`exGraph`/`exNBA` + explicit decidable instances) — `determinizeE`
    emits priority 2, `reach … 4` has card 2 (machine-checked
    `ex_reach_card`).  GOTCHAS: `nba.Tr` is ternary — the instance binder
    must be `∀ q x q', Decidable (nba.Tr q x q')` (not `DecidableRel`);
    opaque projections block instance search — pass `decAcc`/`decTr`
    explicitly at call sites or use `by unfold exNBA; infer_instance`;
    kernel `decide` gets stuck on `Finset` (Quot) — use `native_decide`
    for Finset computations; `decide` refuses goals with free variables
    (use explicit proofs).
  REMAINING: (d) the totality lemma (`hpos` — derive the transition
  hypothesis from NBA totality, so `determinize_spec` needs no `hpos`);
  (f) the acceptance bridge (`DPA.Accepts (determinizeE …) w` from
  `nba_to_dpaσ` — the ∃ᶠ rewording) and multi-step `runE` correctness
  against `macroStateSeq`; ~~(g) optional: the general
  `MergeSpec`/max-collapse mirror (the identity bridge is done)~~ **DONE
  (Oct 1, construction level):** `EMergeSpec` (the Finset-world `MergeSpec`,
  distinct fresh ranks preserved), `mergedEntryE`/`mergeSliceGE` with
  `mergedEntryE_bridge`/`mergeSlice_bridge_gen`, `transitionGE` +
  `transition_bridge_gen`, the executable max-collapse
  (`bannedAt`/`maxCollapseGrp`, the coarsest admissible partition), the
  `EMergeStrategy` interface (identity + max-collapse; the identity spec is
  provably `identityMergeSpec` by `rfl`), and the generic automaton
  `determinizeG` (`mergeSliceGEOpt`/`nextSliceGE`/`dtrG`/`dprioG`) with
  `determinizeG_spec`.  **Language level DONE (Oct 1, stage 4):**
  `StrategyCorr` (the strategy-compatibility relation on merged slices),
  `componentCorr_transSliceM_gen`/`dpRun_corr_G` (the generic run
  correspondence), `prioSeq_eq_pipeline_G`, and **`determinizeG_accepts`**:
  for any `StrategyCorr`-compatible pair, the NBA's language is accepted by
  `determinizeG`.  The identity pair is discharged (`strategyCorr_identity`).
  REMAINING for a concrete non-identity instance: prove
  `StrategyCorr maxCollapseEMergeStrategy (maxCollapseStrategy Q)` (the
  executable greedy equals the abstract `maxCollapseSpec`: coarsest-
  partition uniqueness) and, for Safra, first an executable Safra spec
  (the abstract `safraStrategy` is noncomputable).
  OPTIONAL: differential testing vs an external reference implementation
  (a C++ transcription of det:389–429/1139–1155/434–443), as a second
  oracle AFTER the bridge — the thesis example remains the primary check;
  an implementation that deviates from the thesis literals would mislead.
- ~~WP-EX (d), (f)~~ — **DONE (Sep 30), in `Correctness/Packaging.lean`:**
  - (d) `prune_step_slice_nonempty`: for a total NBA the pruned step slice
    is nonempty (a component state's successor lands in a reduced-successor
    set, which survives `prune`); hence `htrans_of_total` supplies the
    σ-suite's `htrans` for free.  `determinize_spec` now takes `htotal`
    instead of `hpos`, plus a pool-alignment hypothesis `nAbs = c.1.length`
    (the abstract pool is state-dependent).
  - (f) **`determinizeE_accepts`**: for a total NBA,
    `ωAcceptor.Accepts (determinizeE nba (startSlice nba) …) w` whenever
    `ωAcceptor.Accepts nba w`.  Proof route: `dpRun_corr` — the executable
    DPA's run-states correspond to the abstract identity-strategy
    macro-state sequence at every step (induction; `ComponentCorr`
    generalized to two pool sizes; the step fed by `transition_bridge` and
    the carry `componentCorr_transSliceM_identity`, whose dependent-spec
    rewrites are handled by `List.get_of_eq` + matching the internal def
    proof term; `step_bridge`/`transition_bridge` carry an explicit
    `hpool : poolSize = poolSizeE` for the rank arithmetic); then
    `determinize_spec` turns the run correspondence into the `prioSeq`
    equality, and `nba_to_dpaσ`'s `∃ m, ∀ j, ∃ i ≥ j` statement rewords
    via `Filter.frequently_atTop` into `DPA.Accepts`.
- ~~**WP-E (completeness).**~~ **DONE (Oct 1)** — see `determinizeE_complete`/`determinizeE_accepts_iff` in Completeness.lean.  Historical plan: `lem:dpa_to_nba` (det:1916): `DPA.Accepts
  (determinizeE …) w ⟹ ωAcceptor.Accepts nba w`.  **ROUTE CHOSEN (Sep 30):
  thesis-literal** — run-DAG + bad paths + `good(i)` + `lem:goodpieces` +
  the checkpoint DAG + König (det:1536–1953, read from
  `/home/user/phd-thesis/determinization.tex`).  New module
  `Correctness/Completeness.lean` (imports `Packaging`).  The thesis's
  run-DAG IS the macro-state sequence with edges by `reducedSucc`; the
  König finale is free (`Prelim/Konig.konig_finite`); the Kahler form
  `ReducedSplitTree.accepts_iff_leftPath` (proved) is NOT used (alternate
  oracle).  MILESTONES, in order:
  - ~~E0 — witness extraction (det:1691–1705)~~ — **DONE (Sep 30).**
    `exists_rank_witness` in Completeness.lean: from `DPA.Accepts` (via
    the extracted `prioSeq_eq_pipeline`) get `k` with (i.o.
    `domRank = k ∧ k ∈ green`), (eventually no rank `< k` active),
    (`k = 0 →` never red, via the unconditional `zero_not_red`),
    (`0 < k →` finitely often red, via the odd-priority `2k−1`
    contradiction and the pigeonhole `eventually_ge_of_no_iio`).  New
    ComponentOf lemmas: `priority_le_two_domRank_add_one_of_active`,
    `not_mem_red_of_mem_green`, `not_mem_green_of_mem_red`,
    `priority_eq_of_domRank_red`, `domRank_mem_green_or_red_of_red`.
    (Original plan, kept for reference:) From `DPA.Accepts`,
    via the Packaging `prioSeq` bridge (`determinize_spec` +
    `dpRun_corr`), get: `e` even with `∃ᶠ n, prioSeq w n = e` and no
    smaller priority i.o.  Set `k := e / 2` and derive the
    `def:dpanbadefs` hypotheses DIRECTLY from the min-even condition
    (they are the CONVERSES of soundness steps 3–4 — do NOT try to reuse
    `k_never_redσ` itself; its accepting-NBA-run hypotheses are absent):
    (1) `e = 2k`; at the i.o. times `domRank = k` and `k ∈ green`
        (priority = `2·domRank` iff domRank green; the encoding is `2k`
        vs `2·max 1 k − 1` — `priority_even_iff_green`);
    (2) no rank `< k` is i.o. ACTIVE: if `r < k` were active i.o. then
        `domRank ≤ r` at those times and the emitted priority (`2r` or
        `2r+1`) is `< 2k` i.o. — contradiction; hence after some `i'`
        no rank `< k` is active;
    (3) `k` is only finitely often RED: after `i'`, whenever `k` is
        active it IS the domRank, so `k ∈ red` at i.o. times would emit
        the odd `2·max 1 k − 1 ≤ 2k − 1 < 2k` i.o. — contradiction;
    pick `i₀ ≥ 1` after which no rank `< k` is active and `k` is never
    red (`Filter.eventually` of the finitely-often conditions).
  - **E1 — run-DAG + bad paths (det:1557–1568).**  `S_{i,j} :=
    (macroStateSeqσ nba σs ms0 w htrans i).comp.sets ⟨j, …⟩`; edge
    `(i,j) → (i+1,j')` iff `∅ ≠ reducedSucc nba (σ-seq i).comp ⟨j,…⟩
    (w i) ⊆ S_{i+1,j'}`; MARKED iff `reducedSucc … ∩ nba.accept ⊆
    S_{i+1,j'}`; `BadPath p` := consecutive unmarked edges (p : ℕ →
    Σ j, j < arity, or with an explicit bound hypothesis).  INDEX NOTE:
    slice lengths change over time — keep `Fin arity` bounds in the
    definitions; the merge/prune POSITION maps (MergeSpec `grp` +
    `noSkip`/`start0`, prune's slot bookkeeping) are what E2(b,d) consume.
    ~~E1~~ — **DONE (Sep 30).**  `S`, `dagPiece`, `dagEdge`, `dagMarked`,
    `BadPath` (per-piece edge reading matching fig:rundag), plus
    `exists_nacc_of_not_marked` (an unmarked edge carries a
    non-accepting reduced successor) and **`successor_coverage`**
    (`q ∈ Δ(S_{i,j}) → ∃ j'`, `q ∈ S_{i+1,j'}`: step children →
    prune/merge/normalize union preservation → transported to
    `transSliceM` by BARE list equalities, sidestepping the internal
    merge-spec proof).  Remaining for E2's path arguments: the path-level
    extension corollary (nonempty Δ ⇒ an outgoing edge exists) is now a
    direct consequence (coverage + piece nonemptiness).
  - **E2 — `good(i)` + `lem:goodpieces` (det:1691–1913).**  **PROGRESS
    (Sep 30, later):** `rank_exists`/`rankIdx`, `BadFrom`, `goodLeft`,
    `goodSet` + nonemptiness (a); `Regime`; `domRank`-facts;
    `MergeSpec.grp_lt_of_right` (the k-group has nothing to its right);
    `rightChild_k_mem_step`, `k_mem_pruned`, `kSlot` + spec (the
    lineage slot); `leftBound_rank_lt`; `pruneWalk_leading_rank_not_mem`
    (the leading-empty drop); `exists_nonempty_before_of_rank_k_empty`;
    `prune_slice_pos_eq_of_set_eq` / `prune_step_pos_eq_of_rank_eq`
    (uniqueness).  REMAINING (the crux): the **source lemma** — every
    pruned-slice entry has a source nonempty pre-entry at position `h`
    with `count(h) = its slice index` and `h ≤ p` for the unique rank
    position `p` of its rank (the `min`-realization: the emission's rank
    comes from the held or the trailing, both at positions ≥ the held)
    ⟹ the right-side no-entry `kSlot < count(p_E)` via
    `filter_nonempty_position_lt`; then the left-side (leftBound bad-path
    induction + `l_i ≥ lsibling`), then (b)–(f).  `r_i` = the
    index whose rank is `k` (exists for all `i ≥ i₀`: `k` never red ⟹
    never removed; normalized ranks dense — `normalize_rank_lt_length` +
    density); `l_i` = the maximal bad-path starting index `< r_i`, else
    `0` (constructive: descending search bounded by `r_i`; or a max over
    the ∅-if-empty qualifying set — the search bound is `r_i ≤ arity ≤
    |Q|`); `good(i) := ⋃_{j ∈ (l_i, r_i]} S_{i,j}` (a set-union — as a
    `Set Q`).  Sub-arguments, ONE LEMMA PER BUILD CYCLE:
    (a) `good(i) ≠ ∅` (contains `S_{i,r_i}`);
    (b) `S_{i,r_i}` is never merged rightward (C2 `eq_k_right`) nor
        into its left subtree boundary (that set has rank `< k` ⟹ C1
        `lt_k_single`); the boundary set has rank `< k` ⟹ after i₀ it is
        never red/green ⟹ in `step` it always keeps a non-accepting
        successor inheriting its rank ⟹ it starts a bad path ⟹
        `l_i ≥ lsibling`;
    (c) a bad path cannot contain `S_{i,r_i}` (a bad path's states keep
        producing non-accepting successors ⟹ rank `k` never becomes
        green — this mirrors soundness's bad-path/red argument; the
        reusable pieces are the `k_never_red_*` decomposition lemmas,
        NOT `k_never_redσ`);
    (d) no run-DAG edge enters `(l_i, r_i]` from outside (left entry ⟹
        bad path (c); right entry ⟹ rank-`k` set merged rightward (b));
        — fig:intervallschlauch: paths can LEAVE but not ENTER;
        **DONE (Oct 1)**: right side `right_no_entry` (Sep 30) + left side
        `left_no_entry` (below);
    (e) every path starting in `good(i)` either terminates or crosses a
        marked edge by some `i' > i` (an unmarked-forever path is a bad
        path, excluded by (c); finitely many choices ⟹ pick `i'`);
    (f) conclude: `∀ q ∈ good(i')`, `∃ p ∈ good(i)` with a run-DAG path
        `p →* q` crossing a marked edge — marked `⟹ Δ ∩ S' ⊆ F` ⟹ the
        NBA segment visits an accepting state.
  - **E3 — checkpoint DAG + König finale (det:1916–1951).**  Iterate E2:
    `i₀ < i₁ < …` with the pieces; nodes: level 0 = `nba.start`, level
    `j+1` = `good(i_j)`; edges = NBA run segments (level 0: any segment
    from a start state; beyond: segments that VISIT an accept state —
    (f) gives every level-`j+1` node a predecessor); `konig_finite` (S :=
    the level sets, finite by `Set.toFinite`) gives an infinite chain;
    concatenate the segments into an `ωSequence Q` run of the NBA;
    transitions/starts by construction; accept i.o. since every segment
    past level 0 visits accept — package as `ωAcceptor.Accepts nba w`.
  - TIME NOTE: E2 is the thesis's hardest lemma; budget it as the bulk
    (several sessions).  E0/E1/E3 are mechanical by comparison.
- ~~**WP-C (automaton-level packaging).**~~ **DONE (Oct 1):**
  `determinizeE` (WP-EX stage 6), `determinizeE_accepts` (Sep 30,
  NBA ⟹ DPA), `determinizeE_complete` (Oct 1, DPA ⟹ NBA) and the full
  `determinizeE_accepts_iff : w ∈ L(DPA NBA) ↔ w ∈ L(NBA)`.
- ~~M5.1 (Safra strategy)~~ — **DONE (Sep 29).** `safraSpec`/`safraStrategy`
  in MergeTheory.lean (after maxCollapseStrategy): the grouping = the
  intervals spanned by GREEN ranks' complete subtrees
  (`safraStart` = lsibling+1 via the nearest left `≤`-rank; `safraCut` =
  boundaries no green subtree spans; the label by the boundary-increment
  recursion `safraGrpFun`), with all `MergeSpec` fields proved
  (`safraGrpFun_mono`, the counting/no-cut squeeze
  `safraGrpFun_no_cut`, and the rank facts `safraStart_le_rank_lt` /
  `k_le_rank_of_not_cut_self` / `k_lt_rank_of_not_cut_succ`).  DESIGN
  NOTE: the coverage is guarded by `k ≤ rank` (`safraGreen`) — vacuous at
  the real call sites (G = prune's green ⟹ `domRank_le_of_green`), but
  needed to prove C1/C2 for arbitrary (k, G) inputs (the `MergeStrategy`
  interface is total).  ALL THREE STRATEGIES now exist (identity,
  max-collapse, Safra) and plug into the σ-suite by type.
- ~~WP-D~~ — DONE (the crutch discharge + k=0 dissolved; see the header).
- ~~WP-M~~ — DONE (M1–M5.2 + the σ-migration + the zombie cleanup; only
  M5.1/Safra remains, listed above).
- ~~WP-B~~ — superseded by WP-M.

---

# WP-EX — the executable construction (milestone 1 landed Sep 28)

**Goal:** given a concrete NBA and a merge strategy, produce the DPA — with
`nba_to_dpaσ` witnessing correctness of the produced automaton.

**THE DESIGN (settled Sep 28 — the W1–W4 retrofit below is SUPERSEDED):**
the abstract pipeline is stated over `Set Q`, and **finiteness of Q does
NOT make `Set Q` decidable**: `Set Q` is `Q → Prop`, a decision procedure
for an arbitrary predicate is data that no function of the interface type
`∀ s : Set Q, Decidable s.Nonempty` can supply computably (that interface
is inhabited only by `Classical.propDecidable`).  `prune`'s `[dec]`
parameter, `mergedEntry`'s `sInf`, and the Classical searches in
max-collapse are all symptoms of the same representation choice.  The fix
is a **Finset-based executable refinement** (`Exec.lean`, LANDED): the
algorithm mirrored over `Finset Q` where every operation is structural; the
rank bookkeeping (walk consolidation, green/red, domRank, priority, dense
rerank) copies verbatim.  The proofs stay about the `Set`-based defs,
linked by staged bridge theorems.  The old W1–W4 plan (retrofit
computability into the Set defs) is superseded: W1's "supply the dec
instance" is IMPOSSIBLE as stated, and W2/W3 would have changed the
definitions the proofs are about.

**Executable, for the record:** the `normalize` body (pure list
arithmetic) and the rank-signal arithmetic of `prune` (already `List.minD`)
port to the mirror verbatim; only the set operations need the Finset
representation.

**Historical W1–W4 analysis (superseded; kept for the record):**

1. **W1 — the `Set.Nonempty` decidability instance (~20 lines).** For
   `Q` a Fintype with decidable `Tr` (a concrete NBA: `Tr` is a decidable
   relation), every pipeline set (`reducedSucc`, children, prune outputs)
   has decidable membership, and `Set.Nonempty s` is decidable by
   enumeration over `Finset.univ`. Write the scoped instance; supply it at
   the `prune` call sites. This is the root blocker (it makes `prune` and
   `msComponentTransition` computable).
2. **W2 — `mergedEntry`'s `sInf` → `List.minD` (~1–2 h).** `mergedEntry`
   (Pipeline ~1067) is noncomputable because of
   `sInf {x | ∃ i, σ.grp i = j ∧ (ps[i]).r = x}` (Classical). Rewrite as
   `List.minD d (group members' ranks)` (computable; groups nonempty by
   `grp_surj`, default unreachable). The ~15 mergedEntry/mergeSlice lemmas
   re-verify with the same statement shapes (membership/ext-style proofs).
   The iUnion-with-decidable-if is fine once W1's instance exists.
3. **W3 — max-collapse decidability (~1–2 h).** `groupEnd` uses
   `Nat.findGreatest` with the `GroupAdmissible` predicate under
   `open Classical` (Pipeline ~1529–1741). `GroupAdmissible` is a BOUNDED
   ∀ over `Fin ps.length` with decidable rank comparisons — decide it with
   `Finset.decideForAll`-style instances instead of `Classical`, drop the
   `open Classical`; `Nat.findGreatest_spec`-based proofs unchanged. Same
   treatment for `maxGrp`'s `Nat.find`.
4. **W4 — the Examples.lean bridge closes for free.** The 2 documented
   gaps (`thesisPruned = expectedPruned` not `decide`-able because `prune`
   is noncomputable) close by `decide`/`rfl` once W1+W2 land — the pipeline
   on `Fin 6` literals becomes fully evaluatable.

**The packaging (shared with WP-C):**

- `determinize (nba : NBA Q Symbol) [Fintype Q] [DecidablePred ...] (σs :
  MergeStrategy Q) : DPA _ Symbol` with `tr c x := msComponentTransition
  nba c x σs hpos` and `prio c x := (prune (step nba c x)).priority`.
- **Totality:** the transition needs `hpos : 0 < (normalize (prune (step …
  )).slice).length`. For a TOTAL NBA (every state has an outgoing `Tr` on
  every letter — standard for ω-automata) this is derivable: `Q_t ≠ ∅` ⟹
  `setImage(Q_t, x) ≠ ∅` ⟹ some `reducedSucc` ≠ ∅ ⟹ a child entry
  nonempty ⟹ prune keeps it. Land as a lemma (~50–80 lines) or keep
  `htrans` as a hypothesis (the current `macroStateSeqσ` shape already
  does this).
- **State space:** `DPA.Accepts` needs no Fintype on states — cslib's
  `DA` has `tr : State → Symbol → State`, unbounded. So `determinize`
  ships with `MacroStateAt Q` states, no finiteness type-class needed.
  The finiteness claim ("≤ |Q| per transition, from step 1 on") is ALREADY
  a theorem on the reachable sequence (`macroStateSeqσ_poolSize_le_card`);
  a genuine type-level `Fintype` on the bounded component space (re-encode
  `Component` over `Finset Q` + `Fin n → Fin 2|Q|`) is OPTIONAL (+1–2
  days) and only matters for state-count corollaries.
- **The acceptance bridge (~30–50 lines):** `nba_to_dpaσ`'s conclusion
  (`∃ m, (∀ j, ∃ i ≥ j, priority i = m) ∧ Even m ∧ ∀ m' < m, ∃ i₀, ∀ i ≥
  i₀, priority i ≠ m'`) rewords to `DPA.Accepts`'s min-even `∃ᶠ in atTop`
  form (`∃ᶠ` = the ∀ j ∃ i ≥ j form; `¬∃ᶠ` from the eventual-never). Pure
  Filter-logic.
- **Correctness for free:** `Accepts nba w → Accepts (determinize nba σs) w`
  = the bridge + `nba_to_dpaσ` — no re-proof, the construction IS the
  proved one.

---

# The merge specification (M.0 — authoritative, from determinization.tex)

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
  and $\check\alpha(i) := \min\{\tilde\alpha(j) \mid j \in I_j\}$ — the
  union of sets and the MINIMUM of ranks within each interval.
- After merge, `normalize` is applied as before (det:1250–1254).
- **The three strategies (det:1257–1281):**
  1. **Identity / Muller–Schupp**: every index its own interval.
     — LANDED (`identityMergeStrategy`, Pipeline).
  2. **Maximal collapse**: the coarsest partition satisfying the
     constraints. — LANDED (`maxCollapseSpec`, greedy `groupEnd`/`maxEnds`/
     `maxGrp`).
  3. **Safra emulation**: intervals that are not singletons span exactly the
     complete subtree rooted in a GREEN rank; formally the unique smallest
     intervals such that for all $i, l \in I_i$:
     $\tilde\alpha(l) \in G \Longrightarrow \lsibling(l)+1 \in I_i$
     (det:1273–1281); the subtree of $\ell$ spans indices
     $\lsibling(\ell)+1,\ldots,\ell$ (det:513–515). — OPEN (M5.1).
- **Nondeterminism in general (det:1107, 1129–1133, 2403).** Merge is a
  LOCAL choice constrained only by C1/C2 ("not uniquely determined in
  general"); the successor "can [be chosen] dynamically" (det:2403). The
  three listed strategies are DETERMINISTIC LOCAL-DATA instances. Our model:
  `MergeStrategy` = `choose : (ps, k, G) → MergeSpec ps k` (total — the
  identity grouping is always admissible, so inhabitedness is free). The
  per-transition layer is hypothesis-driven and never asks where the spec
  came from; the strategy is consumed only at `macroStateSeqσ` and the
  transition's `σs.choose` site. (A second benign axis, det:2376: the
  rank-assignment permutation when closing gaps — our `normalize`'s
  `mapIdx` rerank fixes one.)
- **Correctness-relevant invariants the proofs rely on:**
  - (det:1481–1483) merge may NOT modify sets with ranks < $k_i$.
  - (det:1493–1496) prune/merge cannot make the $k_i$-cut shorter: for
    prune that would imply a rank < $k_i$ was green; for merge, that it
    collapses ranks < $k_i$ (forbidden by C1).
  - (WP-E later) det:1864–1870: the rank-k set is never merged rightward
    (C2) nor into its left subtree boundary (that has rank < k ⟹ C1).

## M.0.a Merge consequence table (what each downstream proof consumes)

| Property | Needed where | Supplied by |
|---|---|---|
| entries' sets stay pairwise disjoint | seam oblig. (hdj) | unions of disjoint sets |
| entries stay nonempty | seam oblig. (hne) | unions of nonempty sets |
| `< k` entries: singleton, same set, same rank | B3 disjunction direction 1; ψ-family; σ rank density; fresh-classification | C1 |
| position map `grp : Fin pr.len → Fin mg.len` (monotone, no-skip, right-anchored no-skip at `< k`) | the `SlotMap` bundle (StepCtx) | interval structure |
| `rank k` slot unchanged, rightmost member of its group | the ≥k count-up | C2 + min-rank rule |
| min-of-group rank rule | pruned-value classification | definition |

## Representation notes (landed)

- `MergeSpec` = monotone group-label function `grp : Fin ps.length → ℕ`
  with `mono`/`start0`/`noSkip` (contiguous grouping), C1 = `lt_k_single`,
  C2 = `eq_k_right`, `grpMax`, `grp_surj`. NOT a boundary list.
- `mergedEntry`/`mergeSlice` = union + `sInf` of ranks (see WP-EX W2 for
  the computable rewrite).
- KEY INSIGHTS (the σ-layer's foundations, all landed):
  - **density fails under merge** — the sInf-bridge replaces it:
    `mergedEntry_rank_le_of_grp'`, `mergedEntry_rank_lt_iff_exists_lt`;
  - **merged ranks are distinct WITHOUT rank-ordering** — distinct groups'
    infs are infs over disjoint positions (`mergeSlice_ranks_nodup`),
    which lets the normalize machinery apply to the merged slice;
  - **the `< k` region is invariant** — `mergeSlice_trans_lt_k_get`: a
    `< k` position's entry survives merge+normalize with its set exact and
    its dense rank unchanged (C1 singletons), so the σ-component's `< k`
    region IS the identity one reindexed by the slot map.

---

# BUILD HYGIENE (Sep 16 — commit 32940e1; still current)

- **The whole project builds with 0 warnings, 0 errors, 0 sorries.** All
  222 historical warnings were fixed mechanically, none ignored (144 unused
  simp args, 32 `_`-prefixed binders, 25 `push Not`, 4 `take_succ`→
  `take_add_one`, misc lemma swaps, 2 dead rfl suffixes).
- **Linter lessons**: the `<;>` lint asks for the SEQUENTIAL `;` form, not
  deletion — deleting the `rfl` broke 8 proofs where it does work. A
  blanket lemma-name rename must not catch longer names with the
  deprecated one as a prefix (`take_succ` vs `take_succ_cons`).

---

# Lean lessons — operational cheat-sheet (the durable knowledge)

**Workflow:** edit `.lean` → `lake build … 2>&1 | tee /tmp/build_check.log`
→ `grep -c "^error:" /tmp/build_check.log` → fix before writing anything
new. Builds take 2+ min; never re-run to inspect. Never `lake clean`
(deletes 600+ mathlib oleans, 30+ min rebuild). One lemma at a time; commit
only green states.

**`Fin` pitfalls:**
- `simp [Fin.lt_def]` hits recursion — use `rw [Fin.lt_def]`.
- `Fin.cast h` bridges `Fin n` ↔ `Fin m` when `h : n = m`; `(i.cast h).val = i.val` by `rfl`.
- `⟨c.arity - 1, by omega⟩` FAILS (omega can't see `0 < c.arity` from a
  structure field) — use `Nat.sub_lt c.arity_pos _`.
- `Fin.eq_of_val_eq` converts `(a:ℕ) = (b:ℕ)` to `a = b`;
  `Fin.ext`/`Fin.val_inj` the other way.

**omega is linear-only:** no products/exponents. Use `Nat.add_mul`,
`Nat.mul_le_mul_right`, `Nat.pow_succ`. Can't handle `(a ++ suffix).length`
— `simp only [List.length_append]` first. Can't see through `max` atoms —
introduce a plain fvar with linear facts instead. Does NOT identify
`f (m + 1 + 1)` with `f (m + 2)` (no congruence over function arguments) —
bridge syntactic forms with a `have`-ascription (`h' : f (m+1+1) … := h` is
accepted by DEFEQ). Does not propagate an index-equality (`a = 0`) into the
atom `f a` — rewrite the goal first.

**have-fvars are OPAQUE to defeq** — use the constructor literally when
unifying getElem-index proofs. `set`-fvars likewise: instantiate helper
lemmas with the EXPLICIT terms, not the set-fvars. Structure-instance field
goals mention earlier fields via INACCESSIBLE fvars — pass `_` and let
unification instantiate, or state a helper taking the value explicitly.

**Dependent-type `rw`:** fails with "motive is not type correct" when the
goal has `Fin n` terms and the rewrite changes `n` — avoid index-dependence
or use `simp only` (which generalizes proof terms: `simp only [hj]` on a
getElem-index equation inserts `Eq.mpr` casts that BLOCK the subsequent
`exact` — "transport poison"; the working route is term-level: rfl-bridge
getElem↔List.get, then `congrArg (Fin.ext hj)`-style moves, then `rw` the
whole value via `congrArg (fun e : PreEntry Q => e.s)`). `subst` only works
on free variables. Parameterize getElem-lemmas by their bound-proof so
`rw` can match. Keep ONE form (get vs getElem) per lemma statement.
Strict `<` is not defeq to `≤` — bridge with `Nat.le_of_lt`.

**`Nat.find`/`Nat.find_min`/`Nat.findGreatest` take the PREDICATE as an
IMPLICIT** — a bare `Nat.find witness` fails to synthesize `DecidablePred`
(the instance elaborates before the witness's type is known) — use
`@Nat.find (fun n => …) _ witness` or pin the predicate via the expected
type. A `have h := lemma …` whose implicit args appear ONLY in the result
type fails to infer them — annotate the have's type explicitly.
`induction hab` where `hab : a ≤ b` GENERALIZES a and b and mangles the
IH-linkage — induct on the larger index with the smaller fixed, then
case-split `a = b + 1` vs `a ≤ b`. `rw` auto-closes the refl-goal it
produces (drop the redundant `exact le_refl`).

**`Option`/`Classical.choose`:**
- `Option.ne_none_iff_exists.mp h` gives `∃ r, some r = …` (backwards!) —
  use `.symm`.
- `by_cases h : c.parent i` FAILS — `by_cases h : c.parent i = none`.
- For `parent i = some j` extraction: `injection` + `subst` +
  `Classical.choose_spec`.

**`Set` algebra:** `Set.mem_union` needs explicit args.
`Set.mem_iUnion` rewrites all nested `iUnion`s at once (preferred).
`A ∪ B ∪ C` is LEFT-associative — nested `rcases`, not a 3-way pattern.

**`profileLT` gotcha:** `unfold profileLT` creates `let m := min …`
bindings that BLOCK `rw` — use `change` to expand the `let` first.

**`Nat.strongRecOn` pattern** (walkUp/profile chains): state the predicate
as `∀ (d : ℕ) (k : Fin c.arity), measure(k) = d → goal(k)` — makes the IH
usable for recursing on DIFFERENT positions.

**`List.Lex` dependent matching:** `rcases` with 3 patterns FAILS on
`Lex R (a₀ :: …) (b₀ :: …)` — use a helper extracting
`h₁ < h₂ ∨ h₁ = h₂` via `cases h with | rel | cons`, then `omega`.

**List API gaps (use workarounds):** `List.Pairwise.append`,
`List.Pairwise.disjoint`, `List.get_mapIdx`, `List.indexed`,
`List.mem_cons_self` (exists as `mem_cons` patterns), `List.take_of_length_le`
— verify before use; `simp`/`pairwise_iff_get`/manual induction instead.

**`take`/`if_pos`:** `List.take (n+1) (x :: l) = x :: take n l` by `rfl`.
`if_pos hpx` needs `hpx : p x = true`. `dif_pos`/`dif_neg` for `dite`.

**Computability:** `Set.Nonempty` is NOT decidable for arbitrary `Set Q`
even with `Fintype Q` — `Classical.propDecidable` compiles but forces
`noncomputable` and kills `decide`/`native_decide`. The escape routes are
W1–W3 in WP-EX (bounded-enumeration instances for concrete Fintypes +
decidable predicates, `sInf` → `List.minD`, bounded-∀ instances instead of
`open Classical`).

**Structure-design guardrails (the StepCtx/SlotMap experience):** FLAT
fields only (no default-fields needing inline tactic proofs); derived facts
rebuilt INSIDE the consuming lemma from bundle fields (≤10 lines each); the
`est.` budget (~200 lines/lemma) is hard — split along the lemma's own
greek-letter seams instead of `maxHeartbeats` band-aids. No blanket
renames; never weaken/delete existing theorem statements.

---

# Module layout (Sep 28)

```
lean-nbadet/
├── lakefile.toml          # project + cslib git dep (pinned)
├── lean-toolchain         # leanprover/lean4:v4.31.0-rc2
├── LeanNbadet.lean        # library root
├── AGENTS.md              # build workflow rules (mandatory)
├── PLAN.md                # THIS FILE
└── LeanNbadet/
    ├── Automata/Dpa.lean              # DPA (transition-based, min-even) + DBA→DPA calibration
    ├── Prelim/
    │   ├── ReducedSplitTree.lean      # reduced split-trees (WP-E groundwork)
    │   └── Konig.lean                 # König's lemma (proved, reusable)
    └── Determinize/
        ├── MacroState.lean            # Component (line 44), parent (87), idxOf (111) —
        │                              #   proof-side specs (noncomputable, not on the
        │                              #   transition's critical path)
        ├── Pipeline.lean              # CORE: minD/PreSlice/PreEntry, reducedSucc/leftUnion,
        │                              #   step, prune/pruneWalk (969 lines)
        ├── MergeTheory.lean           # MergeSpec/mergedEntry/mergeSlice, the slot map,
        │                              #   identity spec + maxCollapseStrategy (869)
        ├── Normalize.lean             # tree-preserving normalize + dense-rank theory
        │                              #   + the σ-seam rank/count bridges (2582)
        ├── PruneFacts.lean            # prune survival/absorption/non-emptiness/order,
        │                              #   G-phase helpers, seam floors (2737)
        ├── ComponentOf.lean           # preSliceToComponent/msComponentTransition/
        │                              #   transSliceM/initialComponent/priority parity (606)
        ├── Examples.lean              # thesis running example (0 sorries; the
        │                              #   abstract prune bridge is by hand-trace —
        │                              #   the computable Exec.lean mirror is the
        │                              #   machine-checked oracle)
        └── Correctness/
            ├── ProfileTheory.lean     # kcut/profileLEk/profileEqk/profileLT +
            │                          #   profile_stabilizes (pure list theory)
            ├── RankTree.lean          # parent tree, rankProfile laws, rp_idx,
            │                          #   cross-component chain lemmas
            ├── Hpsi.lean              # the ψσ-family (map/value/set+rank-exact/
            │                          #   monotonicity/rank/parent/rankProfile-eq) —
            │                          #   the per-position engine facts
            ├── StepCtx.lean           # the SlotMap bundle + the B/C seam blocks
            │                          #   (gek_seam_*, *_child_*_stepσ)
            └── Soundness.lean        # macroStateSeqσ, run_containmentσ, profileAtσ,
                                       #   hmono_stepσ, step3_4_combinedσ, k_never_redσ,
                                       #   poolSize_ge_k_eventuallyσ, soundnessσ,
                                       #   nba_to_dpaσ (k-free, strategy-pluggable)
```

---

# Bug history (scar tissue — do not regress)

- **`walkUp` fuel-guard bug (session 5):** guard was `if (p:ℕ) < (j:ℕ)`
  but `parent_right_of` gives `j < p`, so the guard was always FALSE —
  `rankProfile` silently returned `[c.rank i]` for all `i`. No build error,
  just wrong semantics. Fixed to `if (j:ℕ) < (p:ℕ)`.
- **`prune` direction bug (session 3):** the first version absorbed
  empty-set ranks into the next non-empty to the RIGHT, contradicting
  det:402–404 ("onto the closest non-empty set to the LEFT"). Fixed by the
  `pruneWalk` restructure (`held` + `trailing`).
- **The flat-model `normalize` (Aug 5):** the original `normalize`
  (`mergeSort` by rank) DESTROYED the rank tree — profiles collapsed to
  singletons and the monotonicity lemma was FALSE. The thesis's `normalize`
  keeps tuple order and only reranks (dense, order-respecting). Lesson: the
  tuple order is load-bearing; only the tie-breaking is free (det:438–439).
- **Phantom proofs incident (session 7):** 8 "proven" lemmas were never
  compiled. Mitigation: the mandatory build-after-every-edit rule
  (AGENTS.md); never mark anything proven without a green build in the most
  recent tool output.

---

# Recent landings (compressed record)

- **Oct 1 — WP-C COMPLETE (the main theorem):** `determinizeE_complete`
  (`lem:dpa_to_nba`) and `determinizeE_accepts_iff`
  (`L(determinizeE nba) = L(nba)`), via `exists_rank_witness` →
  `regime_of_witness` (`green_lt_poolSize` + `arity_succ_gt_of`) →
  `exists_accepting_run`.
- **Oct 1 — WP-E COMPLETE:** E2 `(d/e/f)` + `goodpieces` (the
  span-emptiness count bound, left/right no-entry, the uniform unmarked
  bound, `good_reach`) and E3 `exists_accepting_run` (the checkpoint DAG
  and the König finale).
- **Sep 28 — twin purge (7ee47db):** all identity twins (one-line
  `identityMergeStrategy` instantiations) deleted; one σ-general suite
  remains. −364 lines.
- **Sep 28 — prime collapse + k-free deliverable (351f7d5):**
  `soundnessσ`/`soundnessσ'` merged into one `soundnessσ` (room bounds
  derived inside); `nba_to_dpaσ` lands (det:1441 extraction + soundnessσ).
- **Sep 28 — k=0 dissolved (3af8069):** `hk_pos`/`hk0` were artifacts;
  `kcutLast_eq_mem` now takes the profile's nonemptiness (true ∀k); the
  engine is uniform in k, matching the thesis (1-based `k ≥ 1` definitional
  there). The planned ~80-line k=0 case-A/C lemma was NOT needed.
- **Sep 27 — σ deep half + ζ-phase:** `soundnessσ`-family complete;
  `macroStateSeq` redefined AS the σ-sequence at the identity strategy
  (congruence by redefinition); ~2800 lines of duplicated identity proofs
  deleted.
- **Sep 25–27 — the regime kill** (`poolSize_ge_k_eventuallyσ`,
  07da6a9/bb1bc4d): thesis step 3 at σ — the last mathematical piece of the
  crutch discharge. Route: stabilized profiles all-`< k` + a late
  accepting-successor visit + the RC dichotomy (`profileLT` contra).
- **Sep 23 — discovery:** the level-passing lemma already existed
  (`profileLEk_mono_level`); route (b) was re-deriving it.
- **Sep 16–21 — the M4.4c decomposition:** `step_profile_mono`'s 2000-line
  body dissolved into the StepCtx/SlotMap B/C blocks (hypothesis-based,
  shared by identity and σ sides); the σ C-suite + `step_profile_monoσ` +
  `hmono_stepσ` landed.
- **Sep 16 — build hygiene:** 0 warnings project-wide.
- **Sep 10–12 — the first soundness closure:** h_res (k-never-red) + hgreen
  closed; the A=∅ default switched to `2|Q|+1` (thesis-faithful, det:426).
- **Aug 5 — the flat-model blocker** (see Bug history).

---

*Living document. Updated Sep 30 2026. Soundness complete; WP-EX
complete (Sep 30: totality + `determinizeE_accepts`); M5.1 Safra landed
(Sep 29); WP-E running (thesis-literal route, E0–E3 above); WP-C then
needs only the E3 finale wired into the iff.*

### WP-E E2 detailed progress log (Sep 30, later)

Landed and committed (Completeness.lean unless noted):
- E0: `exists_rank_witness`, `zero_not_red`, `prioSeq_eq_pipeline` (Packaging),
  the priority/red encodings (ComponentOf).
- E1: `S`/`dagPiece`/`dagEdge`/`dagMarked`/`BadPath`,
  `exists_nacc_of_not_marked`, `successor_coverage`.
- E2 definitions: `rank_exists`, `rankIdx`, `BadFrom`, `goodLeft(Cand)`,
  `goodSet`, `goodSet_nonempty` (a), `Regime`.
- E2 structure: `MergeSpec.grp_lt_of_right`, `rightChild_k_mem_step`,
  `k_mem_imgAlphaHat`, `k_mem_pruned`, `kSlot`+spec, `leftBound_rank_lt`.
- E2 walk machinery: `pruneWalk_leading_rank_not_mem`,
  `exists_nonempty_before_of_rank_k_empty`, `pruneWalk_held_emission`,
  `pruneWalk_append_cons_nonempty`, `mem_takeWhile_eq_true`.
- E2 source/count: `exists_source_of_filter_getElem`, `slice_source_count`,
  `slice_rank_source` (the rank is the source's own or a following empty's).
- E2 prune-level no-entry: `kSlot_source_le`, `kSlot_lt_count_of_right`.
- E2 merge-level: `mergedEntry_rank_eq_of_member`, `mergeSlice_ranks_nodup`,
  `merged_lt_k_count_eq`, `frozen_all_below`.
- Uniqueness tools: `prune_slice_pos_eq_of_set_eq`, `prune_step_pos_eq_of_rank_eq`.

REMAINING for the right-side no-entry (`right_no_entry`): the final assembly —
q's child's pruned position = count(pE); grp comparison; the next comp's rank at
g_k = k via `normalize_dense_rank_eq_count` + `mergedEntry_rank_eq_of_member` +
`merged_lt_k_count_eq`; q's target position j' = g_E by component disjointness;
then r_{t+1} = g_k < g_E = j'.  All pieces are available.

### WP-E E2 left-side no-entry — settled design (to implement)

Goal: `q ∈ Δ(S_{t,j})`, `j ≤ l_t`, `q ∈ good(t+1)` is impossible.

Chain (all pieces identified):
1. `goodLeft_ge_leftBound` (done): `l_t ≥ lsibling_t`, and `l_t` (or its
   sentinel region) starts a bad path when `> 0`.
2. **Left-source image bound**: for `j ≤ l_t`, `q ∈ Δ(S_{t,j})`:
   `q`'s target position `grp(count(pE_q)) ≤ wp`, where `wp` is the
   bad path's node at `t+1` from `l_t`.
   - `pE_q ∈ {2j, 2j+1} ≤ 2l_t+1`; the bad path's node comes from
     `bad_step`, which uses the **right child** `2l_t+1` (non-accepting),
     so `count(pE_q) ≤ count(2l_t+1)` (filter monotonicity) and
     `grp` monotonicity gives the bound.
3. **The bad path's node `wp` is a bad-start and lies left of `r_{t+1}`**:
   - bad-start: `wp` is the tail of the bad path (`BadFrom` tail);
   - `wp < r_{t+1}`: either via the strict right-side comparison
     (`grp(count(2l_t+1)) < grp(kSlot)` — strict unless `2l_t+1` is
     absorbed into the k-group), or, in the absorption case, the k-set
     itself would be on a bad path;
   - **k-set not on a bad path** (thesis (c)): a bad path through the
     rank-k set stays on the k-lineage (the right child inherits label
     `k`, `k` never red ⟹ survives; C1/C2 keep the group's rank `k`;
     the normalized dense rank is `k` by the near-side count) ⟹ `k` is
     not green at any later step ⟹ contradicts `∃ᶠ green` in `Regime`.
   - Formally: `BadFrom t j → ¬ (j is the rank-k index)`, by the same
     `bad_step` machinery specialized to the k-lineage.
4. Conclude: `j' ≤ wp ≤ l_{t+1} < j'` contradiction ⟹ `j' ∉ good(t+1)`.

Then (e): pick `i'` with no unmarked path from `good(i)` reaching level `i'`
(König on the unmarked-prefix tree, reuse the `BadReach` shape); (f): assembly.

### WP-E E2 left-closure — DONE (Oct 1)

`left_no_entry` landed: for `goodLeft t = some l`, `j ≤ l`,
`q ∈ Δ(S_{t,j})`, `q ∈ S_{t+1,j'}` and `goodLeft (t+1) = some l'`:
`(j' : ℕ) ≤ l'`.  Supporting lemmas (all landed):

- `takeWhile_getElem_drop` (generic: `(takeWhile p l)[n] = l[n]`);
- `slice_rank_source_span` — the strengthening of `slice_rank_source`
  (now a 3-line corollary): a slice-rank from an empty entry comes from the
  CONTIGUOUS empty block after the source (`∀ m` strictly between ⇒ empty);
- `count_le_kSlot_of_nonempty_lt` — any nonempty `g < p_k` has
  `count g ≤ kSlot` (span case analysis; the key span-emptiness);
- `target_pos_eq_grp_count` — a successor's target position is
  `grp (count pE)` for any step-position carrying it (extracted from
  right_core; piece 2 of the recipe);
- `rankIdx_succ_eq_grp_kSlot` — the next level's rank-`k` position IS the
  k-slot's merged group (extracted from right_core's counting; replaces
  step 5's "k_lineage_step's rank fact" with the position identity);
- `dagEdge_reindex` / `not_dagMarked_reindex` — time-index transports
  `(t + (s+1)) ↔ ((t+1) + s)` for the tail path (the `rw at h` route fails
  on the dependent Fin proofs; `convert` times out on the huge types).

The final assembly follows the recipe (5)/(6): `j' ≤ p 1` via grp
monotonicity; `p 1 ≤ r_{t+1}` via `rankIdx_succ_eq_grp_kSlot`; then either
`p 1 < r_{t+1}` (⇒ `p 1 ∈ goodLeftCand(t+1)` ⇒ `p 1 ≤ l'` by maximality)
or `p 1 = r_{t+1}` (⇒ rank-`k` set on a bad path, contradicting
`not_badFrom_of_rank_eq_k`).

**DONE (Oct 1): (e) + (f) + `lem:goodpieces`.**  Supporting chain
(all landed, Completeness.lean):
- `left_no_entry` returns `∃ l', goodLeft (t+1) = some l' ∧ j' ≤ l'`
  (strengthened — no need to supply the next level's neighbour);
- `UReach`/`URel`/`UnmarkedRun` + **`unmarked_length_bound`**: König
  (`konig_finite`) over the finitely many starting positions of the good
  interval — an infinite unmarked path from `(l_i, r_i]` would be a
  `BadFrom`, excluded by goodLeft maximality / `not_badFrom_of_rank_eq_k`;
- `pred_of_mem_nextComp`: every state of a level-`(t+1)` set lies in a
  reduced-successor set of some level-`t` set (pipeline reverse through
  `normalize_get_s` + `mergeSlice_getElem` + `mem_mergedEntry_s` +
  `slice_source_count` + `step_entry_shape`);
- `goodLeft_succ_some` (from the strengthen left_no_entry);
- `good_pred`: every `q ∈ good(i+1)` has `p ∈ good(i)`, `Tr p (w i) q`,
  and `q ∈ reducedSucc` of the position of `p` (interval preservation via
  left/right no-entry);
- **`good_reach`**: `ancestor` (König.lean, now public) over the good-set
  chain + the `UnmarkedRun` contradiction on the reconstructed position
  path gives the run segment crossing an accepting visit;
- **`goodpieces`**: `∃ S, 0 < S ∧ ∀ q ∈ good(i+S), ∃ p ∈ good(i)` with a
  run segment of length `S` visiting an accepting state.

E3 — the checkpoint DAG + König finale (IN PROGRESS, Oct 1):

LANDED: `RunSeg`/`RunSegAcc` (finite run segments, base/len, with and
without an accepting visit); `reach_from_start` (every macro-state state is
reachable from a start state — `ancestor` over the whole-slice sets +
`pred_of_mem_nextComp`); `ckLen` (the `goodpieces` length via
`Classical.choose`) + positive/spec lemmas; `ckTimes`
(`ts 0 = i`, `ts (j+1) = ts j + ckLen (ts j)`, as a `Nat.rec` over a
`{t // i₀ ≤ t ∧ 1 ≤ t}` carrier) + zero/ge/one_le/succ/mono/le_add.
`Konig.ancestor` made public.

SETTLED DESIGN for the proof (all pieces worked out; the assembly was in
progress when the session ended):
1. level sets `G 0 = nba.start`, `G (j+1) = goodSet (ts j)`;
   relation `RR 0 p q = RunSeg nba w 0 i₀ p q ∧ p ∈ nba.start`,
   `RR (j+1) p q = RunSegAcc nba w (ts j) (ckLen (ts j)) p q`.
   Use `if j = 0 then … else …`-defined LOCAL lets with `dsimp only`
   evaluation lemmas — do NOT define them via `Nat.rec`: a let-bound
   `Nat.rec` value makes typeclass search (`Set.toFinite`!) and defeq
   checks get stuck on metavariables.
2. `konig_finite G RR` with: nonempty (hne / `goodSet_nonempty`), finite
   (`Set.toFinite`, needing `haveI : Finite Q := Finite.of_fintype Q` in
   this context), hR from `reach_from_start` (level 0) and `ckLen_spec`
   (later levels).
3. `choose` the segment functions (`segFun0` for level 0→1,
   `segFun j` for level j+1→j+2 with its 0/len/exec/acc properties).
4. absolute-time `sg : ℕ → ℕ → Q`, `sg 0 = segFun0`,
   `sg (j+1) m = segFun j (m - ts j)`; execution lemmas `sg_exec0`,
   `sg_exec`; boundary `sg_bdry0`/`sg_bdry` (segment ends meet the next
   segment's start at `ts j`).
5. `segIdx n := Nat.find (∃ j, n ≤ ts j)` with spec/min lemmas and the
   characterization `segIdx n = j ↔ n ≤ ts j ∧ (j = 0 ∨ ts (j-1) < n)`;
   the glued `run n := sg (segIdx n) n`.
6. transitions: case on `n+1 ≤ ts (segIdx n)` (same segment) vs
   `n = ts (segIdx n)` (boundary, use `sg_bdry` + the next `sg_exec` at
   its base); acceptance: each `hsegFun_acc j` gives `r < ckLen (ts j)`,
   and `run (ts j + (r+1)) = segFun j (r+1) ∈ nba.accept`, the times
   strictly increasing and unbounded (`hts_mono`/`hts_le`), via
   `Filter.frequently_atTop.mpr` (add `change ∃ᶠ n in atTop, run n ∈ …`
   first: the goal's sequence is the coerced `ωSequence`).
GOTCHAS: dependent `rw [hts_succ j'] at hq'` FAILS on the `goodSet` index
(proof-arg dependency); `simpa only [hts_succ]` also leaves it; use
`(by simpa …)` only if it fires, else apply the lemma directly with the
`ts (j+1)`-indexed hypothesis (defeq of `ts (j+1)` with
`ts j + ckLen (ts j)` makes plain `exact` work in most spots). `omega`
treats `ts (0+1)` vs `ts 1` and `segIdx n` vs `Nat.find …` as DISTINCT
atoms — supply arithmetic facts in the same syntactic form (`have hm :
ts 0 < ts (0+1) := hts_mono 0`) or rewrite first. `convert … using 2` is
usable on the `sg` goals but `convert` on the huge DAG types can time out.
`subst` fails on `segIdx n = 0` (not a variable) — use `rw`.

E3 — DONE (Oct 1): `exists_accepting_run` in Completeness.lean — the
checkpoint DAG with `konig_finite`, the `sg` absolute-time segment
functions, and the `segIdx`-indexed glue produce `∃ ss, nba.Run w ss ∧
∃ᶠ n, ss n ∈ nba.accept`.  See the E2-log note above for the trap list
(the glue works and the pitfalls are recorded).

**WP-C — DONE (Oct 1).**  The E0 → Regime bridge and the iff are landed:
- `green_lt_poolSize` (fresh D6 ranks are never green),
- `arity_succ_gt_of` (the k-persistence step: `k` survives since not red
  and in `img(α̂)`; the frozen count gives `≥ k` ranks `< k`, so the filter
  is strictly shorter than the pruned slice; the next arity is the slice
  length),
- `regime_of_witness` (choose `i₀` a green time past both thresholds;
  `hk_card` and the `hlt` base from `green_lt_poolSize`, `hlt` by the
  `arity_succ_gt_of` induction),
- **`determinizeE_complete`** (`exists_rank_witness` + `regime_of_witness`
  + `exists_accepting_run`) and **`determinizeE_accepts_iff`** (with
  `determinizeE_accepts`).

THE COMPLETENESS DIRECTION (`lem:dpa_to_nba`) AND THE AUTOMATON-LEVEL IFF
ARE COMPLETE.  Historical note (the analysis that found the shape): most
Regime fields are immediate from the witness (`hno_small`/`hk_nred` from
the `∀ᶠ` clauses, `hgreen` from the i.o. clause, `hi₀` from the
thresholds); the two hard fields were `hk_card : k < Fintype.card Q` and
`hlt : ∀ i ≥ i₀, k < arity i`.

ANALYSIS (Oct 1, second pass) — the key fact that makes the bridge work
with the D6 *distinct* fresh ranks (not the thesis's all-`n+1` dummy):
**a fresh (left-child) rank is never green.**  A fresh rank `poolSize+j`
occurs at exactly one pre-slice position (`2j+1`, by `step_entry_leftChild`
+ `step_ranks_nodup_gen`); for it to be in `green = img(α̃) ∩ ranksAtEmpty`
it would have to be both the min of a consolidation interval containing
`2j+1` and the rank of an empty entry; but the interval is contiguous and
`x_l < 2j+1` (the survivor is nonempty and cannot BE `2j+1`), so it
contains an even position of rank `< poolSize ≤ poolSize+j` (or an earlier
odd position with a smaller fresh rank) — the min is strictly smaller.
Hence `k ∈ green ⟹ k < poolSize_i = arity_i` AT GREEN TIMES, giving
`hk_card` (`poolSize ≤ |Q|` via `macroStateSeqσ_poolSize_le_card`).
`hlt` then persists past `i₀` by the k-lineage induction: with no rank
`< k` active and `k ∉ red`, every component rank `v < k` has its
right-child entry of rank `v ∈ img(α̂)`, so `v ∈ red` unless `v ∈ img(α̃)`
— all `0..k-1` survive; `normalize_dense_rank_eq_count` +
`merged_lt_k_count_eq` + `frozen_all_below`-style counting then give the
k-entry the dense rank exactly `k` in the next component, so `k < arity`
carries over.  Choose `i₀` to BE a green time to land the base case.

TO BUILD (one lemma per cycle): (1) **DONE Oct 1** — `green_lt_poolSize`
in Completeness.lean: `r ∈ (prune (step nba c x)).green → r < poolSize`.
Proof: an empty rank-r step entry with r ≥ poolSize is a left child at
position `2p` with r = poolSize+p; the rank `r` occurs uniquely at `2p`
(`step_ranks_nodup_gen` + `step_entry_leftChild`); the pruned rank-r entry
has a nonempty source i whose emission rank ≤ source rank
(`nonempty_entry_survives_prune_rank_le` + `prune_slice_set_injective` +
the get/getElem bridge); `slice_rank_source_span` forces i < 2p, and the
source (left child then, rank poolSize+q ≥ r ⟹ q ≥ p ⟹ i = 2q ≥ 2p, or
right child, rank < poolSize < r) contradicts.  Uses the D6 distinct fresh
ranks — this is also where the formalization's choice pays off.
(2) a non-circular `frozen_all_below_of` (parameter-based: no-active +
`k < 2|Q|+1` + `k < arity i`; `frozen_of_arity_geσ` already has the right
shape — `frozen_all_below` itself only uses `hno_small`/`hk_card`/`hlt`,
not `hk_nred`/`hgreen`); (3) the `hlt` persistence induction: if `k <
arity i` then every component rank `v < k` survives (`v ∈ img(α̂)` via the
right child; `v ∉ red` forces `v ∈ img(α̃)`), the count of surviving ranks
`< k` is exactly `k`, and `normalize_dense_rank_eq_count` + the identity
`mergeSlice` give the k-entry dense rank `k` at level i+1; base case at a
green time; (4) assemble `regime_of_witness` and the final theorem
`determinizeE_complete` / the iff with `determinizeE_accepts`.
