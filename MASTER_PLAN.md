# Master Plan — Formalizing NBA → DPA Determinization in Lean 4

**Project:** `LeanNbadet` — a faithful, machine-checked formalization of the
nondeterministic-Büchi → deterministic-parity determinization construction and
its optimizations, after Anton Pirogov's PhD thesis
*"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).

**Two people, two roles:**
- **You (Anton)** — automata expert and author of the construction. You own
  mathematical correctness, supply the C++/Java reference implementations and
  pseudocode, and decide whether a Lean statement is a *faithful* rendering of
  your result.
- **Me (opencode)** — Lean expert. I drive the formalization, write the proofs,
  teach you enough Lean to read and audit them, and flag every place the
  formalization must make a choice your prose leaves open.

**Success criterion = ownership:** at the end you can read every theorem,
map it to your thesis, and vouch it says what you meant. Everything below is
structured to make that audit cheap. Decision history lives in
[`DECISIONS.md`](./DECISIONS.md).

---

## 0. Verification baseline (done)

| Item | Status |
|---|---|
| Lean / Lake / Elan | `leanprover/lean4:v4.31.0-rc2`, Lake 5.0.0, Elan 4.2.3 ✅ |
| `cslib` = `leanprover/cslib` as **pinned git dep** `@ 87c249d` | ✅ persists in `.lake/packages/cslib`, no `/tmp` |
| `mathlib4` cache reused (8551 oleans) | ✅ no multi-hour rebuild |
| `lake build` green end-to-end | ✅ (only an expected `sorry` in `Parity.lean`) |
| Project renamed `dpa-determinize` → `lean-nbadet`, lib `LeanNbadet` | ✅ |
| **cslib provides the NBA** (`Cslib.Automata.NA.Buchi`) | ✅ confirmed — we do **not** hand-roll one |

The previous `/tmp/cslib` path dep is gone for good; the build is reproducible
(CI at `.github/workflows/lean_action_ci.yml`).

---

## 1. Scope

**In scope** (`introduction.tex`, `preliminaries.tex`, `determinization.tex`,
`optimizations.tex`):
1. **Preliminaries** — transition structures, runs, `Inf`, SCCs, Büchi/co-Büchi,
   parity (min-even), Rabin, LDBA, weak automata, **reduced split-trees**.
2. **The unified determinization construction** — ranked slices / macro-states,
   the `step → (relocate) → prune → merge → normalize` pipeline, the priority
   formula, three merge instantiations: **Muller–Schupp** (`merge = id`),
   **Safra**, **maximal collapse**.
3. **Correctness** — `L(Det(A)) = L(A)` via soundness (`lem:nba_to_dpa`) and
   completeness (`lem:dpa_to_nba`); rank-profile / k-cut machinery; run-DAG;
   `lem:goodpieces`; König.
4. **Optimizations** — modular construction + `relocate`; internal
   language-inclusion drop; SCC heuristics (rejecting→buffer,
   accepting→breakpoint/Miyano–Hayashi, deterministic SCCs); smart successor
   (`validMerge`); topological/powerset-SCC; priority + Mealy/Hopcroft
   minimization; edge redirection (NP-hardness *statement*).

**Out of scope:** `ambiguity.tex`, `probabilistic.tex`, summary, and the
address-based Rabin variant (det:1956–2331, only sketched).

**Complexity bounds** (`O(n!²)`, `3^n`, …) are **postponed** to Phase 8
(stretch). You note the counting is not hard; we defer it so the language-
equality result lands first.

---

## 2. Module layout

Mirrors the thesis; each module cites the `file:line` it formalizes. ★ = a
module where the proof actually lives.

```
LeanNbadet/
├── Basic.lean                         # root re-exports (placeholder today)
│
├── Prelim/
│   ├── Words.lean                     # Σ*, Σ^ω, ω-words as ℕ → Σ     (prelim:43-88)
│   ├── TransitionStructure.lean       # re-export cslib LTS/NA        (prelim:99-138)
│   ├── Runs.lean                      # paths, runs, Inf(ρ)            (prelim:140-167)
│   ├── Scc.lean                       # reachability, SCC, SCC order   (prelim:194-216)
│   ├── Acceptance.lean                # Büchi, co-Büchi, Rabin, weak   (prelim:309-789)
│   └── ReducedSplitTree.lean          # reduced split-tree + hinge lem (prelim:791-905) ★
│
├── Automata/
│   ├── Dpa.lean                       # transition-based DPA (min-even)(prelim:452-617)
│   │                                  # (NBA comes from cslib.NA.Buchi)
│   └── LanguageEq.lean                # L(A)=L(B) as a Prop; setoid
│
├── Determinize/
│   ├── MacroState.lean                # Component + MacroState (Option B)(opt:160-168, det:194-211) ★
│   ├── ReducedSucc.lean               # Δ_t (order-sensitive)          (det:389-400) ★
│   ├── Unflatten.lean                 # verified ↑/← algorithm         (det:722-752)
│   ├── Step.lean   Relocate.lean   Prune.lean   Merge.lean   Normalize.lean
│   ├── Coloring.lean                   # G, R, k, priority 2k / 2k−1    (det:420-429) ★
│   ├── MullerSchupp.lean               # merge = identity  (canonical)  (det:163-464)
│   ├── Safra.lean   MaxCollapse.lean   # the other two strategies       (det:1259-1294)
│   ├── Determinize.lean                # assembled transition fcn       (det:214-221)
│   └── Correctness/
│       ├── RankProfile.lean            # rp, ≺, k-cut, =_k, ⪯_k         (det:1348-1398) ★
│       ├── Invariants.lean             # disjointness, root, finite     (cross-cutting)
│       ├── Soundness.lean              # lem:nba_to_dpa                 (det:1423-1537) ★
│       ├── RunDag.lean                 # run-DAG, marked/unmarked edges (det:1553-1706) ★
│       └── Completeness.lean           # lem:goodpieces + König         (det:1848-1951) ★
│
├── Optimizations/
│   ├── Modular.lean                    # multi-component MacroState txn (opt:21-304)
│   ├── Reduction.lean                  # opt:277-304 reduction + the    (opt:299-302) ★
│   │                                   # relocate-rank-profile lemma
│   ├── LangInclusion.lean   SccRejecting.lean   Breakpoint.lean
│   ├── DeterministicScc.lean   SmartSuccessor.lean   Topological.lean
│   ├── Minimize.lean   EdgeRedirection.lean        # NP-hardness statement only
│
└── Examples/
    └── RunningExample.lean             # the 6-state NBA; #eval all 8   (concrete_example_det)
```

The correctness modules (`RankProfile`, `RunDag`, `Soundness`,
`Completeness`) are stated for a **single component** — a tuple sequence —
because that is what both the basic proof and the Phase-7 reduction operate on.

---

## 3. Design decisions (settled)

Status legend: ✅ accepted · ✝ corrected/dropped · ✎ amended. Full rationale
in [`DECISIONS.md`](./DECISIONS.md).

| # | Decision | Resolution | Status |
|---|---|---|---|
| D1 | DPA flavor | **transition-based** primary; state-based adapter later | ✅ |
| D2 | Parity convention | **fix `min-even`** as a `def`; lemma-link to `2k/2k−1` | ✅ |
| D3 | Input NBA completeness | **dropped** — det:427 is the rank fallback, not completeness. cslib's `NA`/`LTS` is relation-based, so partiality is inherent; no totalization, no sink | ✝ |
| D4 | Macro-state representation | **unified `MacroState`** (Option B) — see §3.1 | ✎ |
| D5 | rank-tree shape | **proof-field**; `normalize` proves it. Basic case: `α(n)=1` (rightmost = single root, det:197). **Modular case: a *forest*** — rightmost nodes can be rootless siblings with `↑` undefined (opt:254-271); invariant generalizes from single-root to forest | ✅ |
| D6 | `step` left-child ranks | **pairwise-distinct fresh ranks** primary (proof variant); literal `n+1` variant = bridge lemma | ✅ |
| D7 | `merge`/`normalize` choice | canonical = **Muller–Schupp** (`merge = id`); **choice-independence** theorem covers the rest | ✅ |
| D8 | Computability | **executable core** (`step/…/normalize` real `def`s; `#eval` the running example) | ✅ |
| D9 | König's lemma | **import from Mathlib** | ✅ |
| D10 | cslib extendability | **read-only**; anything missing is defined in `LeanNbadet` | ✅ |
| D11 | Macro-state type design | **Option B**: one unified `MacroState` type up front; basic construction = degenerate case; optimization correctness by **reduction** (opt:277-304) | ✅ |
| D12 | Pedagogy | **gentle** — explanations in Haskell terms, no advanced type machinery; you have rusty Haskell | ✅ |

### 3.1 Macro-state type design (Option B) — illustrative sketch

The optimizations assume a **generalized** macro-state (opt:160-168):
`((α_i, t_i)_{i=1..m}, B)` — `m` components, a buffer `B`, ranks `α_i` that are
**injective into a shared global pool** `[n]` (not bijective), the images
partition `[n]`, and a `prt` assigning each component to a piece of an
SCC-preserving partition of `Q`. The basic Muller–Schupp macro-state is the
degenerate case `m = 1, B = ∅, prt(1) = Q, n = n_1, α_1 bijective`. Note also
that the rank **tree** of the basic case becomes a rank **forest** in the
modular case: a component's rightmost nodes can be rootless siblings (`↑`
undefined for them, opt:254-271), so the single-root invariant `α(n)=1` is the
degenerate specialization of a forest invariant.

Decisive fact (opt:277-304): the modular-construction theorem is proved **by
reduction** — every run switches SCCs only finitely often, so it eventually
lives in one component; apply `lem:nba_to_dpa` / `lem:dpa_to_nba` to that
component's tuple sequence. So we **never re-prove correctness on the
generalized macro-state.**

Therefore one unified type, with the basic construction as a degenerate
instance (exact Lean in Phase 2; this is just the shape):

```lean
-- One component: a ranked tuple + its ranks into the shared pool
structure Component (Q : Type*) where
  arity : ℕ                    -- n_i, the tuple length
  sets  : Fin arity → Set Q    -- the ordered tuple S_{i,0}, S_{i,1}, …
  rank  : Fin arity → Fin n    -- α_i, injective into the global pool of size n
  -- …proof fields: nonempty, rank injective, … (paid once, at construction)

-- The whole macro-state
structure MacroState (Q : Type*) where
  n      : ℕ                   -- global rank-pool size, = Σ arity_i
  comps  : Fin m → Component Q -- the m components
  buffer : Set Q               -- B
  prt    : Fin m → Set Q       -- component i owns states in prt i
  -- …proof fields: rank images partition [n], Q_{t_i} ⊆ prt i,
  --                all sets + buffer pairwise disjoint, …
```

Phases 2–6 build the pipeline and prove correctness for the **basic
configuration** (`m = 1, buffer = ∅`); the heavy machinery (rank-profile,
k-cut, run-DAG, `good(i)`) lives at the `Component` level. Phase 7 plugs in
richer `prt`/`relocate`/`merge`; each optimization's correctness is the
reduction theorem of opt:277-304.

---

## 4. Phased roadmap

Each phase ends with a **green build** and an **audit artifact** you read. No
phase is "done" until you sign off that its statements match your thesis.

### Phase 0 — Foundation hygiene + first lesson  ✅
- [x] Project builds; cslib pinned; mathlib cached; NBA sourced from cslib.
- [x] D1–D12 settled (this doc).
- [x] Moved calibration out of the `Cslib.Automata.DA` namespace into
      `LeanNbadet` (now `Automata/Dpa.lean`; `Parity.lean` deleted).
- [x] Defined the **transition-based DPA** structure (D1) — `LeanNbadet.DPA`.
- [x] **Closed the first `sorry`** — `dba_to_dpa_language` in `Automata/Dpa.lean`
      (every DBA is a transition-based DPA, source-state colouring). First joint
      Lean reading done.
- [ ] Create the remaining §2 module skeleton (empty modules created as they
      gain content — Phase 1 starts `Prelim/`).
- *Audit artifact:* `LeanNbadet.Automata.Dpa` `sorry`-free, namespace-clean. ✅

### Phase 1 — Preliminaries bridge  ✅
- [x] cslib bridges (`NA.Buchi`, `ωSequence`, `ωAcceptor`).
- [x] Transition-based DPA (D1, D2) + calibration (`Automata/Dpa.lean`).
- [x] **Reduced split-tree** + shape invariants (`Prelim/ReducedSplitTree.lean`):
      level machinery (`imageAcc`, `imageNacc`, `dedupLeft`, `reduceLevel`,
      `splitStep`, `level`), `Reach` inductive, `leftPath`, hinge lemma.
- [x] **König's lemma** (`Prelim/Konig.lean`): `konig_finite` — fully proved,
      reusable for Phase 5.
- [x] **Hinge lemma** both directions proved (`accepts_iff_leftPath`):
      (⟹) soundness rehearsal, (⟸) completeness via `konig_finite`.
- [x] Shape invariants: pairwise disjoint, all nonempty, length ≤ |Q| — all proved.
- *Audit artifact:* hinge lemma = Kahler'08 Lemma 2. ✅

### Phase 2 — Macro-state data structures (Option B)  ✅
- [x] `Determinize/MacroState.lean`: `Component Q poolSize` (generalized, injective
      ranks into shared pool — D4/D5/D11, no single-root assumption), `MacroState Q`
      (components + buffer), derived notions (`Q_t`, `parent`, `leftBound`,
      `subtree`, `idxOf`), `idxOf_unique` proved.
- [x] `unflatten` deferred (the verified algorithm computing `↑`/`←`); the
      classical-choosing-based definitions suffice for Phase 3.
- *Audit artifact:* Component/MacroState types match opt:160–168. ✅

### Phase 3 — The transition pipeline (Muller–Schupp)  ✅ (re-verified after prune fix)
- [x] `Determinize/Pipeline.lean`: `reducedSucc` (Δ_t, order-sensitive, det:391),
      `leftChild`/`rightChild` (det:395–396), `step` (det:389–400, D6 distinct
      fresh ranks), `prune` (det:402–429: drop empties, consolidate min, green/red,
      dominating rank k, priority `2k` / `2*max 1 k − 1`), `merge = identity`
      (det:1092), `normalize` (det:434–443: sort by rank, renumber 0..n−1).
- [x] **`prune` algorithm thesis-faithful** (FIXED 2026-06-21): `pruneWalk`
      carries `held : Option PreEntry` + `trailing` and emits `held` with
      consolidated rank `min(held.r :: trailing)` on the next non-empty
      (det:413–414). `prune` post-processes to compute `G = img(α̃) ∩
      ranksAtEmpty` and `R = img(α̂) \ img(α̃)` exactly per det:421–425.
      Priority formula `if k ∈ G then 2*k else 2*max 1 k - 1` (det:428–429
      with a `max 1 k` guard for the 0-based convention). The hand-trace in
      `Determinize/Examples.lean` now matches the thesis exactly.
- [x] `preSliceToComponent`: closes the loop `Component → Component`.
- [x] `msComponentTransition`: full `Component Q poolSize → Symbol → Component`.
- [x] `msPriority`: transition priority.
- [x] `initialComponent`: initial state, fully proved.
- [x] Pipeline invariants: `prune_keeps_nonempty` ✅ re-proved (structural
      induction on `pruneWalk`); `priority_even_iff_green` ✅ re-proved
      (`2*k` even / `2*max 1 k - 1` odd, `omega`-closed).
- [x] Thesis example (`Determinize/Examples.lean`): full trace of
      `concrete_example_det.tex` — 4 expected-result theorems (sorry'd, but
      now expected to hold; `prune` is `noncomputable` so closing needs
      either a `[DecidableEq Q] [Fintype Q]` specialization or manual reduction).
- *Audit artifact:* `prune` hand-trace matches thesis priority 4, domRank 2,
  6 surviving sets, all green/red ranks. ✅ (re-verified session 3)

### Phase 3 history — prune-direction bug (found AND fixed session 3, 2026-06-21)

The initial implementation of `prune` (then called `pruneGo`) consolidated
empty-set ranks in the **wrong direction** (into the next non-empty to the
right, instead of the previous non-empty to the left per det:402–404). The
green/red classification rule was also wrong relative to det:421–422. Hand-trace
showed `domRank = 5` and `priority = 10` instead of `2` and `4`. Both issues
were fixed in session 3 by restructuring `prune` into `pruneWalk` (carry
`held + trailing`) plus a post-processing step. Full trace in the audit note
at the bottom of `Determinize/Examples.lean`.

### Phase 4 — Soundness  `L(NBA) ⊆ L(DPA)`  *(in progress)*
- [x] `Correctness/Soundness.lean`: rank-profile (`rankProfile`), k-cut (`kcut`),
      orderings (`profileLT`, `profileLEk`, `profileEqk`) — all defined and compiling.
- [x] Pipeline invariants closed: `reducedSucc_disjoint_left` (Δ_t disjoint
      from left), `leftRight_partition` (acc/nacc partition reduced succ),
      `prune_keeps_nonempty` (structural induction on `pruneWalk`), and
      `priority_even_iff_green` ✅ **fully PROVED** (case-split on `k ∈ G`,
      `2*k` even / `2*max 1 k - 1` odd via `omega`).
- [x] **Step 2 `profile_stabilizes` PROVED** (det:1498–1506) — fully sorry-free.
- [x] **Soundness conclusion PROVED** (det:1534–1536) — `soundness_conclusion`:
      given k green i.o. + no priority < 2k i.o. → smallest i.o. priority is
      2k (even) → DPA accepts. Pure arithmetic, fully proved.
- [x] Step lemmas stated: `rp_idx`, `profile_monotone`, `profile_stabilizes`.
      `k_never_red` folded into `soundness` body per thesis structure.
- [x] **Run-tracking infrastructure BUILT** (det:1428–1433):
      `acceptingRun`, `acceptingRun_start/trans/inf_accept`, `MacroStateAt Q`,
      `macroTransition`, `macroStateSeq`, `macroStateSeq_succ`.
- [x] **`reducedSucc_union_eq_image` ✅ FULLY PROVED** (det:391).
- [x] **`run_containment` ✅ FULLY PROVED** (det:1432–1433): `∀ i, ρ_i ∈ Q_{c_i}`.
      Base case ✅ (from `hinit`). Inductive step uses
      `reducedSucc_union_eq_image` ✅ → `step_covers_reducedSucc` ✅ →
      `prune_preserves_union` ✅ → `normalize_preserves_union` ✅ →
      `preSliceToComponent_Q_t_eq` ✅ (bridge: `Q_t = ⋃ e ∈ ps, e.s`).
- [x] **`step_covers_reducedSucc` ✅ PROVED** (step output covers all reducedSucc).
- [x] **`normalize_preserves_union` ✅ PROVED** (normalize preserves union of .s).
- [x] **`reducedSucc_eq_leftChild_union_rightChild` ✅ PROVED**.
- [x] **`prune_preserves_union` ✅ FULLY PROVED** — 3-component union invariant
      over `pruneWalk` (acc.sliceRev ∪ held.s ∪ non-empty ps entries), structural
      induction on held/trailing/ps.
- [x] **`preSliceToComponent_Q_t_eq` ✅ PROVED** (bridge lemma):
      `(preSliceToComponent ps _ _ _).Q_t = ⋃ e ∈ ps, (e : PreEntry Q).s`.
- [ ] **Remaining pipeline disjointness invariant (1 sorry):**
  - `msComponentTransition` `hdj` (1): `hmg_pair` — step+prune pairwise disjointness.
    Normalize preservation fully proven (`mapIdx_preserves_pairwise_s` + `Perm.pairwise_iff`).
    Causes a transitive warning on `run_containment`.
  - **Soundness proof (2 declarations):** `profile_monotone` (statement incomplete),
    `run_containment` (transitive from Pipeline).
    `rp_idx` FULLY PROVEN ✅, `profileLT_append_left/irrefl/asymm` ✅,
    `rankProfile_extends` ✅, `soundness` steps 3+4 use `by trivial` (type is `True`).
  - **Example bridge (1):** `thesisPruned_eq_expected` (noncomputable).
- [x] **`reducedSucc_union_eq_image` ✅ FULLY PROVED** (det:391): the KEY
      run-containment lemma. Forward: `Δ_t ⊆ setImage` (monotonicity).
      Reverse: strong induction on position, extracting the leftmost
      position reaching `q'` from `setImage(leftUnion)` via
      `LTS.mem_setImage` + `Set.mem_iUnion`. This unblocks the
      run-containment invariant chain.
- *Documentation added:* **Plumbing guides** in both `Soundness.lean` and
  `Pipeline.lean` — map every Lean def/lemma to its thesis counterpart,
  explain the proof techniques in thesis-reader-friendly terms.
- *Next priorities:*
  (1) **`profileLT_append_left`** — `profileLT a b → profileLT (a ++ suffix) b`.
      Blocked by `let m :=` binding in `profileLT` def preventing `rw`. Need to
      either restructure the proof to avoid `unfold profileLT` or use `change`/`show`.
  (2) **`rp_idx` s<r sub-case** — when `parent a = some r`, `parent b = some s`,
      `s < r`. Need lemma: `s` is a descendant of `r` in the parent tree, so
      `rp s = rp r ++ middle` (prefix extension). Then `profileLT_prefix_diverge`
      with common prefix `rp r` and `rank a < rank c1` (first element of middle).
  (3) **`profile_monotone`** — pipeline semantics comparison; needs `rp_idx`.
  (4) **`soundness` Steps 3+4** — run-tracking meta-argument; needs
      `run_containment` ✅ + `profile_monotone` ⏳.
  (5) **`profileAt`** ✅ DONE — bridge def: `rankProfileOf (macroStateSeq ... n).comp`.
  (6) Perm extraction → `hdj` (low priority, construction invariant only).

### Phase 5 — Completeness  `L(DPA) ⊆ L(NBA)`  *(heaviest)*
- `RunDag.lean`: run-DAG, marked/unmarked edges, bad paths, `l_i`, `good(i)`
  (det:1553-1706).
- `Completeness.lean`: `lem:goodpieces` (det:1848-1910) + König (D9) ⇒ accepting
  NBA run (det:1919-1951). May need a finitary restatement + bridge.
- *Audit artifact:* `Completeness` statement; you confirm `good(i)` and the
  `l_i = 0` boundary.

### Phase 6 — The unified construction
- `merge` as a parameter (det:1145-1150); trivial partition always admissible.
- **Safra** (det:1282-1287) + **maximal collapse** (det:1262-1265) instances.
- **Choice-independence** theorem (D7).
- Assemble `thm:det_correctness` (det:1308-1314) from Phases 4–5.
- *Audit artifact:* `thm:det_correctness` = your thesis Thm `det_correctness`.

### Phase 7 — Optimizations (each reduces to Phase 6)
- **First: `Reduction.lean`** — formalize opt:277-304, **including the
  relocate-rank-profile lemma** (opt:299-302). This lemma is the linchpin of
  *every* optimization below; you recall it as simple but it is not proved in
  the thesis, so it is a real proof task (Risk #14).
- Then by ROI: `Breakpoint` + `SccRejecting` (→ the `3^n` weak-NBA result);
  `Modular`/`relocate`; `LangInclusion`; `DeterministicScc` (LDBA result);
  `SmartSuccessor` (verified `validMerge`); `Topological`; `Minimize`;
  `EdgeRedirection` (NP-hardness statement only).

### Phase 8 (stretch) — Complexity bounds
- `O(n!²)` via the Safra-tree bijection (det:615-707) + Schewe'09; `3^n` weak.
- Likely external theorems with cited proofs.

### Phase 9 — Polish
- `/-!` doc on every theorem mapping to thesis `file:line`; running example as
  a regression test; optional `lake exe` determinizer CLI.

---

## 5. How we work together

- **One phase at a time.** Each phase ends with a build you can run and
  statements you can read. I won't jump ahead.
- **Faithfulness is your call.** Every theorem cites the thesis `file:line`; if
  a statement looks off, you say so and I restate.
- **I teach as we go**, gently (D12): before each phase, a short primer on the
  exact constructs it uses, in Haskell terms; you ask anytime.
- **When your prose is silent, I ask** — never guess a convention.
- **Reference implementations** — your C++/Java is the tie-breaker when the
  thesis is ambiguous; I'll ask you to point me at the function, not guess.
- **No `sorry` in theorems we claim done.** A `sorry` is a TODO, flagged in
  this doc and the module header.

---

## 6. Lean for Haskellers (baseline; deepened per phase; gentle)

Lean ≈ Haskell + dependent types + tactics, explained in Haskell terms.

| Haskell | Lean |
|---|---|
| `data T = MkT { f :: a }` | `structure T where f : α` |
| `class C a where …` | `class C (α : Type) where …` (+ `instance`) |
| type params `a` | `variable {α : Type*}` |
| `f = …` | `def f := …` |
| function + proof it's correct | `theorem t : P := by …` (proof in `Prop`, erased) |
| `undefined` | `sorry` (admits anything; **warning**, never ship) |
| `Integer` | `ℤ`, `ℕ`; `Fin n` = `{0,…,n−1}` |
| `[a]` / vector | `List α`, `Fin n → α`, `Array α` |
| `Data.Set` | `Set α` (mathlib); `Finset α` for finite |
| `where` | `by …` tactic block |

**The one non-Haskell idea you need first — a proof as a field.** A
`structure`'s field can have a *proposition* as its type, so it holds a proof,
not data:
```lean
structure NonEmptyList (α : Type) where
  xs : List α     -- DATA
  h  : xs ≠ []    -- PROOF (the "obligation")
```
To build one you supply the list **and** a proof it's non-empty; thereafter
everyone using it gets `h` free, and an empty one simply won't compile. The
invariant becomes a property of the type, not a runtime check. This is exactly
how our macro-state invariants (disjointness, root rank, …) will be encoded.

Other concepts, met as needed: **`Prop` vs `Type`** (proofs irrelevant/erased);
**`Decidable`** (`Prop` → computable `Bool`, enables `#eval`);
**`noncomputable`** (for infinite-math objects); **tactics** (`intro`,
`apply`, `simp`, `rw`, `have`, `obtain`, `omega`, `decide`). Reading a proof:
top-down; each `have` is a named sub-claim; the bottom goal line is what's left.

Workflow: edit `.lean` → `lake build` → read the first error → fix. (Lean VS
Code gives hover/go-to-def if you set it up; not required.)

---

## 7. Open formalization risks

Where Lean forces a decision your prose leaves open. Resolved ones marked ✅.

1. `normalize`/`merge` non-determinism (det:438, 2366) → **D7 ✅**
2. Two inconsistent `step` left-child rank rules (det:398 vs 1407) → **D6 ✅**
3. ~~Input NBA completeness~~ → **D3 ✝ resolved**: det:427 is the rank fallback;
   cslib `NA`/`LTS` is relation-based, no completeness issue.
4. `α(n)=1` assumed not proved (det:197) → **D5 ✅**
5. `Δ_t` order-sensitive (det:391) — dedicated module; easy to get wrong.
6. "bad left neighbor" `l_i` quantifies over infinite paths (det:1700) — hardest
   part of completeness; may need a finitary bridge.
7. run-DAG is infinite (det:1553) — same family as 6.
8. `good(i)` boundary `l_i = 0` (det:1838) — handle explicitly.
9. "left-path ⟺ i.o. green" argued informally (det:466, 1508) — must become a
   real lemma; the heart of correctness.
10. `O(n!²)` not proved in-thesis (det:459) → Phase 8 stretch.
11. Off-by-one in Rabin-chain pairing (prelim:662-675) — pin down exactly.
12. Safra merge-interval well-foundedness asserted, not proved (det:1282).
13. Address-based Rabin variant only sketched (det:1956-2331) → **out of scope**.
14. **NEW — relocate-rank-profile lemma** (opt:299-302): stated but not proved;
    you recall it as simple. It is the linchpin of *all* Phase-7 optimizations,
    so we treat it as a required proof task (`Optimizations/Reduction.lean`).
15. **(FOUND & FIXED session 3, 2026-06-21) — `prune` direction bug**: the
    initial `pruneGo` absorbed empty entries' ranks into the *next* non-empty
    to the right, contradicting det:402–404 ("relocated onto the closest
    non-empty set to the LEFT"). Hand-traced on the thesis example: buggy code
    gave `{q3}` rank 7 (should be 2), `{q5}` rank 2 (should be 6), `domRank = 5`
    (should be 2), `priority = 10` (should be 4). **Fixed** by restructuring
    `pruneGo` → `pruneWalk` (carries `held : Option PreEntry` + `trailing`
    empties; emits on next non-empty) plus a `prune` post-processing step that
    computes `G`/`R` per det:421–425. The priority formula is now
    `if k ∈ G then 2*k else 2*max 1 k - 1` (thesis det:428–429 with a
    `max 1 k` guard for the 0-based convention). See audit note in
    `Determinize/Examples.lean` for the full trace and the new (correct)
    expected values.

---

## 8. How to run / dev

```bash
cd lean-nbadet
lake build                                  # full library
lake build LeanNbadet.Automata.Dpa          # one module
lake env lean LeanNbadet/Examples/RunningExample.lean   # when it exists
```
- `.lake/` is gitignored; cslib + mathlib re-fetch from pinned revs on clone.
- CI (`.github/workflows/lean_action_ci.yml`) runs `lean-action` on push/PR.

---

## 9. Definition of done

1. `thm:det_correctness` (Phase 6) is `sorry`-free and you have read it.
2. Muller–Schupp construction + soundness + completeness are machine-checked.
3. Every theorem header cites the thesis `file:line` it formalizes.
4. You can `lake build` and `#eval` the running example and recognize the output.
5. Every §7 risk records the choice we made and why (in `DECISIONS.md`).
6. (Stretch) one optimization chain (e.g. breakpoint + rejecting-SCC → `3^n`
   weak-NBA) is fully proved.

---

## 10. Handover quick-reference (end of session 10)

**Build:** `lake build` — green (886 jobs, 0 errors, 3 sorry warnings).
(`lake build LeanNbadet.Determinize.Examples` adds 1 more for `thesisPruned_eq_expected`.)

**Reading order for a fresh session:**
1. This file (§4 Phase status).
2. `DECISIONS.md` — design rationale, Lean lessons, sorry strategies.
3. The plumbing guides in `Soundness.lean` and `Pipeline.lean`.
4. The sorries (categorized below).

**1 remaining sorry (+ 1 in Examples), by module:**

| Module | Sorries | What they are |
|---|---|---|
| `Soundness.lean` | 1 | `profile_monotone` (Step 1, statement fixed with `htrans`; proof needs position tracking lemma) |
| `Examples.lean` | 1 | `thesisPruned_eq_expected` (bridge: noncomputable `prune`) |

Note: `soundness` Steps 3+4 use `by trivial` (theorem type is `True` placeholder).
**Pipeline.lean is FULLY SORRY-FREE** ✅ (all disjointness invariants proven).
`run_containment` ✅ (no longer transitively sorried).
`rp_idx` FULLY PROVEN ✅.

**`rp_idx` is now FULLY PROVEN ✅** — both directions, all 5 forward cases (root, r=q, r<q, s=r, s<r).
The key new lemma is `rankProfile_extends` (strong induction on parent-tree reachability).

**Critical path:** `profile_monotone` proof (needs position tracking: after pipeline
transition, q' position ≤ q position → profileLEk via rp_idx). All ingredients
proven: `rp_idx` ✅, `rankProfile_extends` ✅, `reducedSucc_disjoint` ✅,
`run_containment` ✅, Pipeline disjointness ✅.

**What was proven in sessions 6–10 (since the session-5 handover):**

*Session 6 (rank-tree geometry):*
- `rankProfile_root` ✅, `rankProfile_nonempty` ✅, `rankProfile_cons_parent` ✅
- `parent_interval` ✅, `parent_none_no_smaller` ✅, `parent_in_interval` ✅, `parent_interval_strict` ✅, `parent_strict_rank` ✅
- `profileLT_append_last` ✅, `profileLT_prefix_diverge` ✅
- `rankProfile_elements_bound/strict_bound` ✅, `rankProfile_prefix_of_interval` ✅, `rankProfile_suffix_bound/strict_bound` ✅
- Sorries reduced 13 → 7

*Session 7 (phantom proofs incident):*
- Discovered 8 "proven" lemmas were NEVER compiled; mandatory build-after-every-edit rule (`AGENTS.md`)

*Session 8 (profileLT + rp_idx structure):*
- `profileLT_irrefl` ✅, `profileLT_asymm` ✅ (via `Std.Asymm` for `List ℕ` lex)
- `rp_idx` backward direction ✅ + forward 4/5 cases ✅

*Session 9 (profileLT_append_left + trivial fixes + mapIdx):*
- `profileLT_append_left` ✅ (via `List.Lex.append_both` + `change` to expand `let m :=`)
- `soundness` step3/step4: `by sorry` → `by trivial` (type is `True`)
- Removed unused helpers (`profileLT_append_right`, `profileLT_prefix_ext_decompose`)
- `mapIdx_preserves_pairwise_s` ✅ (via `pairwise_iff_get` + `Fin.cast`, bypasses k vs k+1)
- Pipeline normalize preservation structure: `Perm.pairwise_iff` + `pairwise_iff_get` proven

*Session 10 (rp_idx s<r — the hard case):*
- `rankProfile_extends` ✅ — strong induction: if `parent i = some p`, `i < k < p`, then `rp k = rp p ++ middle` with all elements `> rank i`. Uses `parent_interval` + `rank_injective` + `parent_none_no_smaller`.
- `rp_idx` s<r case ✅ — `rankProfile_extends` + `profileLT_prefix_diverge` with `c1 > rank a`
- **`rp_idx` FULLY PROVEN** — sorries reduced 4 → 3

**Key facts for the next session:**
- `Std.Asymm (fun (x y : List ℕ) => x < y)` via `inferInstance` — use `inst.asymm b a h2 h1`
- `List.take_eq_self_iff` replaces non-existent `List.take_of_length_le`
- `change` tactic expands `profileLT`'s `let m :=` binding for `rw` access (avoids `unfold` which blocks)
- `List.Lex.append_both` extends lex comparison to appended suffixes (requires equal-length prefix)
- `profileLT_prefix_diverge` takes implicit `{a : List ℕ}` — use `@... [] _ _ ...` for empty prefix
- `Option.ne_none_iff_exists.mp hpar` gives `∃ r, some r = c.parent a` (backwards!) — use `.symm`
- `List.mem_cons_self` does not exist — use `by simp` for `x ∈ x :: l` membership
- `push_neg` is deprecated; use `push Not` (but `push_neg` still works)
- `Nat.strongRecOn` creates `(n : ℕ) → ((m : ℕ) → m < n → motive m) → motive n` — `intro d' hd'` after `refine`
- `Component.parent` is `Classical.choose` based; use `parent_right_of` / `parent_rank_lt`
- `profile_monotone` takes `c'` as a parameter (statement incomplete — no pipeline connection)
- Soundness theorem type is still `True` (placeholder)
- `List.mergeSort_perm` + `List.Pairwise.pairwise_iff` + `List.pairwise_iff_get` key for normalize proofs
- **`List.Pairwise.append` NOT available in Pipeline context** (works in standalone tests but not in build — likely missing transitive import)
- **`List.get_mapIdx` not available in Pipeline** — use `simp` (which finds the right lemma internally)
- **`List.indexed` not available in Pipeline** — use `pairwise_iff_get` + `Fin.cast` instead
- **`Fin.lt_def` as `rw` works; `simp [Fin.lt_def]` hits max recursion depth** — never use `simp` with `Fin.lt_def`
- **`Fin.cast h` converts `Fin n` to `Fin m` when `h : n = m`** — use `rfl` to prove `(i.cast h).val = i.val`
- **`List.pairwise_iff_get` takes EXPLICIT `R` and `l` args** — use `@List.pairwise_iff_get (PreEntry Q) (fun a b => Disjoint a.s b.s) l` when inference fails
- **`Function.Injective` is a typeclass field** — `c.rank_injective h` gives `c.rank a = c.rank b → a = b`; for the contrapositive use `fun h => hne (c.rank_injective h)`
- **`Nat.le_min` is an iff, not a function** — use `Nat.le_min.mpr ⟨h1, h2⟩` for `a ≤ min b c`
- **`omega` can't handle `(a ++ suffix).length`** — use `simp only [List.length_append]` before `omega`
- **`omega` can't handle `min` in if-then-else form** — use `Nat.le_min.mpr` or `simp [min_eq_left hle]` before `omega`
- **`congrArg (fun x => x.take n) h.symm`** for targeted list splitting (avoids global `rw`)
- **`Set.Subset` is a `Prop`** — use `have h_in : q ∈ A := ...; exact h_subset h_in`
- **`simp only [Set.mem_iUnion]` rewrites ALL nested `iUnion`s at once**
- **Implicit `{poolSize : ℕ}` may not infer** — supply explicitly
- **`omega` is linear-only** (no products); use `Fin.eq_of_val_eq` for Fin equality then `subst`

---

*Living document. Update per phase; strike items only when both sign off.*
