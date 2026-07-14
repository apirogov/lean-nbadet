# Decisions Log (LeanNbadet)

> **Workflow rule (mandatory, read first):** always pipe `lake build` output to
> a temp file (e.g. `lake build ... 2>/tmp/build_err.log`) and inspect with
> `Read`/`Grep`. NEVER re-run the same slow build command repeatedly to inspect
> errors one at a time. Builds take 3+ minutes; re-running is wasteful.

Append-only record of every design choice and correction, with rationale, so
the formalization stays auditable. Matches the `D#` keys in
[`MASTER_PLAN.md`](./MASTER_PLAN.md) §3.

Format: **ID — decision — rationale — date/trigger.**

---

## D0-infrastructure

- **cslib source = `leanprover/cslib`, pinned git dep `@ 87c249d`.**
  *Rationale:* the previous setup used `path = "/tmp/cslib"`, which is wiped on
  reboot (it was already gone) and is non-reproducible in CI. A pinned git dep
  lives in `.lake/packages/cslib`, persists, and re-fetches from the rev.
  Identified via the Lean Reservoir (registry) — `cslib` = *Computer Science*
  Library, maintained under `leanprover`. *Trigger:* kickoff; corrected an
  earlier wrong guess at the upstream URL.

- **Project renamed `dpa-determinize` → `lean-nbadet`; lib `DpaDeterminize` → `LeanNbadet`.**
  *Rationale:* the project's scope is broader than "DPA determinize" (full
  construction + optimizations); name reflects the actual subject. Reused the
  existing project rather than creating fresh, to preserve the calibration code
  and CI.

---

## D1 — transition-based DPA primary
The construction emits a priority *per transition* (det:428); the state-based
DPA definition (prelim:467) is a later quadratic conversion (prelim:583).
Formalize the transition-based DPA as the primary object; provide a small
state-based adapter later. *Accepted.*

## D2 — fix `min-even` parity
stated once at prelim:472 and used implicitly. Fix it as a `def`, with a lemma
linking it to the `2k/2k−1` priority formula. Parametrizing invites bugs.
*Accepted.*

## D3 — DROPPED (corrected)
Originally proposed "preprocess the NBA with a rejecting sink for totality",
citing det:427. **Correction (Anton):** det:427 is the rank fallback
`k := |Q|+1`, *not* about NBA completeness. Moreover cslib's `NA`/`LTS` stores
transitions as a relation (`State → Symbol → State → Prop` ≡ `Δ ⊆ Q×Σ×Q`),
so partiality is inherent — there is no completeness requirement and no
totalization needed. `NA.totalize` exists in cslib if we ever want it for the
executable, but it is not a correctness prerequisite. *Closed.*

## D4 (→ D11) — unified `MacroState` (Option B)
Originally proposed a single `RankedSlice` as the macro-state. **Amendment
(Anton):** the optimizations assume a *generalized* macro-state (opt:160-168):
`((α_i, t_i)_{i=1..m}, B)` — `m` components, buffer `B`, ranks `α_i`
**injective into a shared pool `[n]`** (not bijective), images partition `[n]`,
plus `prt`. The basic macro-state is the degenerate case `m=1, B=∅`.
Resolution: **Option B** — one unified `MacroState` type from Phase 2, basic
construction as a degenerate instance, optimization correctness by reduction
(opt:277-304). Avoids a Phase-7 retrofit. See `MASTER_PLAN.md` §3.1.

## D5 — root invariant as a proof-field
`α(n) = 1` (rightmost set is the rank-tree root) is *assumed* in det:197. Make
it a proof-field of the macro-state, so `normalize` must *prove* it restores
the invariant each step (det:435-439). Generalizes in the modular case: the
rank **tree** becomes a rank **forest** — rightmost nodes can be rootless
siblings with `↑` undefined (opt:254-271), so the single-root `α(n)=1`
invariant becomes a forest invariant. *Accepted, with Anton's clarification
that the modular rank structure is a forest, not a single rooted tree.*

## D6 — pairwise-distinct fresh ranks primary
The literal construction (det:398) gives all `step` left-children the same
rank `n+1`; the correctness *proof* (det:1407) uses pairwise-distinct fresh
ranks (needed for `↑`/`←` to be well-defined on pre-slices). Formalize the
**distinct-fresh variant** as primary; prove equivalence to the literal
variant as a bridge lemma. *Accepted (Anton: "exactly").*

## D7 — canonical = Muller–Schupp; choice-independence
`merge`/`normalize` admit many valid choices ("any works", det:438, 2366).
Lean needs a function: pick the **simplest** = Muller–Schupp (`merge =
identity`), then prove a **choice-independence** theorem (all admissible
choices give language-equivalent DPAs). This is the standard Lean idiom for
"any choice works" and keeps faithfulness independent of our tie-break.
*Accepted (Anton: "if this is how such degrees of freedom are handled, fine").*

## D8 — executable core
`step`/`relocate`/`prune`/`merge`/`normalize` are real computable `def`s, so
the running example can be `#eval`'d and checked against
`concrete_example_det.tex`. Executability beats a purely existential
construction for auditability. *Accepted.*

## D9 — König from Mathlib
Used at det:1947 (and prelim:904). Import rather than re-prove. *Accepted.*

## D10 — cslib read-only
If a notion is missing (transition-based DPA, Rabin, reduced split-tree), we
define it in `LeanNbadet`, never patch cslib. (NBA is **not** missing —
`Cslib.Automata.NA.Buchi`.)*Accepted.*

## D11 — macro-state type design = Option B
See D4. *Accepted.*

## D12 — gentle pedagogy
Anton: rusty Haskell, not used to advanced type machinery. All Lean is
explained in Haskell terms, with plain records/functions/sets; no type-level
fireworks unless necessary. *Accepted.*

---

## Other tracked items

- **Workflow rule (mandatory): always pipe `lake build` output to a temp file
  and read it with `Read`/`Grep`, NEVER re-run the same slow build command
  repeatedly.** `-Rationale:* `lake build` on this project takes 3+ minutes;
  re-running it to inspect each error wastes time and context. Instead:
  ```bash
  lake build LeanNbadet.Determinize.Pipeline 2>/tmp/build_err.log
  ```
  then use `grep -c "error:" /tmp/build_err.log` to count, and `Read` with
  `offset`/`limit` or `Grep` to inspect specific errors. This rule was added
  after the user explicitly called out the wasteful re-running pattern.

- **NBA input model = `Cslib.Automata.NA.Buchi`** (cslib already provides it;
  NA extends LTS, the relation-based transition structure). *Corrects the
  earlier plan's `Automata/Nba.lean`.* No hand-rolled NBA.

- **Complexity bounds postponed (Phase 8, stretch).** Anton: "state complexity
  is not that hard but yes we postpone." Land the language-equality result
  first.

- **Risk #14 — relocate-rank-profile lemma (opt:299-302).** Asserted in the
  thesis, not proved; linchpin of *every* Phase-7 optimization. Anton recalls
  it as simple but does not recall details. Treated as a required proof task
  in `Optimizations/Reduction.lean`. *Open until proved.*

---

## Session log (Phases 0–3, 2026-06-21)

### Key results delivered
- `konig_finite` (König's lemma, finite-set form) — **fully proved**, reusable.
- Split-tree hinge lemma `accepts_iff_leftPath` — **both directions proved**.
- All 3 shape invariants — **proved** (pairwise disjoint, nonempty, length ≤ |Q|).
- DPA calibration `dba_to_dpa_language` — **proved**.
- Full transition pipeline (`step`/`prune`/`merge`/`normalize`/`priority`) —
  implemented, with Component→Component loop closed.
- Thesis example traced (`concrete_example_det.tex`): priority 4, G={2,6}, R={5}, k=2.

### Key Lean lessons learned (cumulative across sessions)

**Tactics / term-elaboration quirks:**
- **`push_neg` + bundled predicates:** Use `structure` (like `IsPrefix`) to keep
  negation atomic. Flat `∧`-chains cause `push_neg` to over-decompose.
- **`subst` on lambda-bound vars:** Unreliable. Use `cases (Nat.le_antisymm …)`.
- **`Nat.rec` iota** does NOT fire in `exact`/`rfl`. Use top-level
  `noncomputable def` with pattern-match + `Classical.epsilon` for dependent choice.
- **β-reduction:** `(fun _ => qj) 0` does NOT reduce in some contexts. Use
  `cases k` or `rw` instead of relying on β-defeq.
- **`omega` is linear-only.** Will NOT prove goals involving products of
  variables (e.g., `init * B + B = (init + 1) * B`) or exponentiation. Use
  explicit rewriting with `Nat.add_mul`, `Nat.mul_le_mul_right`,
  `Nat.mul_assoc`, `Nat.mul_comm`, `Nat.pow_succ`. **`ring` / `ring_nf` /
  `nlinarith` are NOT available** in this build configuration (no
  `import Mathlib.Tactic.Ring` pulled in transitively).
- **`Nat.mul_le_mul_right` signature:** first explicit argument is `k : ℕ`,
  THEN the proof `n ≤ m`. NOT the proof first.
- **`Fin` idioms:** `Fin.last arity` returns `Fin (arity+1)`, not `Fin arity`
  — use a `rootPos` field. `OfNat (Fin n) 0` needs `0 < n` as instance, not
  as structure field. `⟨i.1, i.2⟩` for `i : Fin n` IS defeq to `i` (so the
  identity `rank := fun i => ⟨i.1, i.2⟩` is trivially injective: `intro _ _ h; exact h`).
- **`List.mem_cons`** (not `List.mem_cons_iff`) is the simp lemma name.
- **`le_refl _`** is a term, not a tactic. Inside a tactic block use
  `exact le_refl _` or `exact Nat.le_refl _`. The `rfl.le` shorthand does NOT work.
- **`rw [...] at h` can fail to match** when `h`'s type has `let`-chains
  (e.g., from `prune`'s post-processing). Use `change ... at h` to first
  put `h` into a simpler defeq form.
- **`List.length_eq_zero` does not exist** in this toolchain. Use `simp` or
  `omega` instead.

**Decidability / computability:**
- **`Set.Nonempty`** is not decidable for arbitrary `Set Q` even with
  `Fintype Q`. Use `attribute [local instance] Classical.propDecidable` to
  make `if e.s.Nonempty then ... else ...` compile; this forces the
  enclosing `def` to be `noncomputable`.
- **`native_decide` requires the underlying definitions to be computable** —
  it FAILS on functions marked `noncomputable` (e.g., `prune`).
- **Dot notation for namespaced defs** fails inside a `namespace`:
  `def List.minD` inside `namespace LeanNbadet.Determinize` defines
  `LeanNbadet.Determinize.List.minD`, which is NOT found by `xs.minD d`
  (dot notation looks for `List.minD`). Fix: move such defs to file scope
  (before `namespace`).
- **`List.finRange` / `Nat.find?`** don't exist in this toolchain. Use
  `List.range` + manual Fin wrapping.

**mathlib-specific:**
- **`Even (2 * n)`:** mathlib defines `Even a := ∃ k, a = k + k` (NOT `2 * k`).
  Supply `⟨n, by omega⟩` — `⟨n, rfl⟩` fails because `2 * n` is not defeq to
  `n + n`. For `¬ Even (2 * max 1 n - 1)`, use `intro ⟨m, hm⟩; omega` together
  with `Nat.le_max_left 1 n`.

**Induction technique:**
- **Recursive proofs with `termination_by`** work better than
  `induction X using Nat.strongRecOn` when the motive doesn't naturally
  depend on `X`. The latter loses the connection between the case variable
  and `X` (the case variable becomes an opaque nat, and `hhi : f i ≤ hi` is
  not generalizable). Instead write a recursive `if ... then ... else ...`
  with `termination_by hi - lo` and let `decreasing_by omega` discharge it.
- **`induction hji with | refl => ... | @step k jk ih => ...`** for
  `hji : j ≤ i`: the `step` case provides `k : ℕ`, `jk : j ≤ k`, and
  `ih : f k ≤ f j`. To use the chain fact inside, explicitly
  `have hk := hanti k; exact le_trans hk ih`.
- **`rw` only rewrites the first match.** For goals like
  `(a₀::la).foldl f 0 < (b₀::lb).foldl f 0`, `rw [Nat.zero_add]` rewrites
  only `0 + a₀`, leaving `0 + b₀`. Use `simp only [Nat.zero_add]` to
  rewrite all matches, or use `have h_la := ...; rw [h_la]` with explicit
  instantiations.
- **Avoid recursive `rw` of recursive functions.** `rw [h_foldl_init, h_foldl_init]`
  on `L.foldl f init` can apply `h_foldl_init` to the recursive subterm
  (`L.foldl f 0`), causing infinite descent. Use explicit
  `have h_la : la.foldl f a₀ = ... := h_foldl_init a₀ la; rw [h_la]` instead.
- **`Nat.pow_succ`** in this Lean version is `n^(m+1) = n^m * n`
  (NOT `n * n^m`). When you need the form `n * n^m`, follow with
  `rw [Nat.mul_comm]` to commute. The mismatch causes
  `apply Nat.mul_le_mul_right` failures since the RHS coefficient form
  differs by commutativity.

**Arithmetic lemmas cheat-sheet** (since `omega` is linear-only):
- `(a + b) * c = a*c + b*c` ⟵ `Nat.add_mul`
- `1 * n = n` ⟵ `Nat.one_mul`
- `(a * b) * c = a * (b * c)` ⟵ `Nat.mul_assoc`
- `a * b = b * a` ⟵ `Nat.mul_comm`
- `n^(m+1) = n^m * n` ⟵ `Nat.pow_succ` (note: commuted from `n * n^m`)
- `n ≤ m → n * k ≤ m * k` ⟵ `Nat.mul_le_mul_right k` (k is the **first**
  explicit argument, not the proof!)
- `a < b → ∀ k, k + a < k + b` ⟵ `Nat.add_lt_add_left` (returns a function;
  apply to the common `k` to get the result).
- `x ≤ x + y` for `y ≥ 0` ⟵ `by omega` (linear in x, treating x as opaque).

### ⚠️ Phase-3 prune-direction bug — FOUND AND FIXED (session 3, 2026-06-21)

The initial `pruneGo` (Pipeline.lean) consolidated empty-set ranks in the
wrong direction relative to thesis det:402–404 ("onto the closest non-empty
set to the LEFT"). The buggy code absorbed them into the next non-empty to
the right. Hand-trace on `concrete_example_det.tex`:

| emit | set  | buggy Lean rank | thesis rank |
|------|------|-----------------|-------------|
| pos 2 | {q3} | 7               | 2 (min of interval [2,6)) |
| pos 6 | {q5} | 2               | 6 (min of interval [6,9)) |

Bug consequences: domRank = 5 (should be 2), priority = 10 (should be 4).
Two of the four thesis-example sorries were *false as stated* until fixed.

The green/red classification rule (`pending.filter (· ≠ newRank)`) also did
not match the thesis formula `G := img(α̃) ∩ {α̂(j) | Ŝ_j = ∅}` (det:421–422):
it both included ranks not in `img(α̃)` and excluded `newRank` itself.

**Fix:** restructured `pruneGo` → `pruneWalk` (carries
`held : Option PreEntry` + `trailing` empties; emits `held` with consolidated
rank `min(held.r :: trailing)` on next non-empty). The `prune` function
post-processes the walk to compute `G`, `R`, `k`, priority exactly per
det:421–429. Priority formula is now `if k ∈ G then 2*k else 2*max 1 k - 1`
(thesis `2k-1` with a `max 1 k` guard for the 0-based convention so the
formula is well-defined for `k = 0`).

`prune_keeps_nonempty` and `priority_even_iff_green` were both re-proved for
the new structure. Full hand-trace verifying the fix (priority=4, domRank=2,
6 surviving sets, G/R/k all matching thesis) is in the audit note at the
bottom of `Determinize/Examples.lean`.

### Sorries (6 declarations; key milestones this session:
###        `reducedSucc_union_eq_image` ✅ (det:391, run-containment linchpin),
###        `reducedSucc_disjoint` ✅, `reducedSucc_eq_leftChild_union_rightChild` ✅,
###        `step_covers_reducedSucc` ✅, `normalize_preserves_union` ✅,
###        `prune_preserves_union` ✅ (NEW this session — 3-component union invariant
###        over pruneWalk, full structural induction on held/trailing/ps cases),
###        `profile_stabilizes` ✅, `profileLT_rank` ✅,
###        `soundness_conclusion` ✅, `preSliceToComponent` fully sorry-free,
###        4 thesis example VALUE theorems closed,
###        `run_containment` ✅ (NEW this session — full step-by-step pipeline
###        membership preservation chain with bridge lemma
###        `preSliceToComponent_Q_t_eq`: Q_t = ⋃ e ∈ ps, e.s),
###        `preSliceToComponent_Q_t_eq` ✅ (NEW bridge lemma),
###        `profileAt` ✅ NEW bridge def (rankProfileOf ∘ macroStateSeq ∘ run_containment),
###        `rankProfile_nonempty` ✅ NEW helper,
###        `rankProfile_last` ✅ NEW helper (last of profile = leaf rank))
- 1× `msComponentTransition hdj` (disjointness preservation chain).
- 1× `rp_idx` (rank-tree well-foundedness + `rankProfile_cons_parent`).
- 1× `rankProfile_cons_parent` (NEW — fuel-monotonicity sub-lemma needed).
- 1× `profile_monotone` (pipeline semantics, Step 1; needs `rp_idx`).
- 2× `soundness` Steps 3+4 (run-tracking + pipeline).
- 1× `thesisPruned_eq_expected` (bridge: noncomputable).

### Run-tracking + run-containment (det:1428–1433) — BUILT session 4
- `acceptingRun`: extracts ρ from `ωAcceptor.Accepts nba w` via `Classical.choose`.
- `acceptingRun_start/trans/inf_accept`: the three properties (start ∈ Q₀,
  transitions via Tr, inf-acceptance).
- `MacroStateAt Q`: packages a `Component Q poolSize` with its `poolSize`,
  needed because the arity changes at each transition (prune drops entries).
- `macroTransition`: applies one step of the pipeline.
- `macroStateSeq`: the recursive sequence `ℕ → MacroStateAt Q`.
- `macroStateSeq_succ`: the successor equation (provable by `simp`).
- `run_containment` theorem: `∀ i, ρ_i ∈ Q_{c_i}`. Base case ✅ from `hinit`.
  Inductive step: uses `reducedSucc_union_eq_image` ✅ to show
  `ρ_{i+1} ∈ ∪_j reducedSucc(S_j)`, extracts position k, then needs
  pipeline membership preservation (step covers reducedSucc → child non-empty
  → survives prune → merge=id → normalize preserves sets). The last step
  is sorry'd — clear strategy, standard invariant-preservation argument.

### Next: resume Phase 4 soundness
With prune fixed, the construction is thesis-faithful. Priorities:
1. `profile_stabilizes` + `last_rank_ge_k` — pure list arithmetic, no
   dependency on prune internals.
2. `step_children_disjoint` to unblock `preSliceToComponent`.
3. Make `prune` computable on `Fin 6` (via `[DecidableEq Q] [Fintype Q]`)
   to close the 4 example sorries by `decide`.
4. Rank-tree well-foundedness → `rp_idx`, `profile_monotone`.

### Session 2 history (Phase 4 start — for reference)
- `Correctness/Soundness.lean` created with all definitions + lemma statements.
- 5 pipeline invariants proved in session 2: `reducedSucc_disjoint_left`,
  `leftRight_partition`, `prune_keeps_nonempty`, `priority_even_iff_green`
  (cons case only), `k_never_red` (trivial).
- **Key refactoring:** Promoted `prune`'s `where go` helper to top-level
  `pruneGo` so its equational lemmas are available for `induction`. ALL
  future prune proofs should go through `pruneGo` (not `prune.go` which
  no longer exists).

---

## Session 4 Lean lessons (2026-07-09) — set-algebra & inductive-proof gotchas

Encountered while proving `prune_preserves_union` via generalized induction
on `pruneWalk`. Cost ~2h of trial-and-error; captured here to prevent
repetition.

### `Set.mem_union` and `Set.mem_iUnion` quirks

- **`Set.mem_union.mp` does NOT exist.** `Set.mem_union` is a `theorem`
  taking explicit args `(x a b : Set α)`, so it is NOT an `Iff` value and
  the `.mp` projection fails with `Unknown constant`. Use either:
  - `(Set.mem_union _ _ _).mp h` (explicit placeholder args), or
  - `rw [Set.mem_union] at h` then `rcases h with h₁ | h₂`.
- **`Set.mem_iUnion` IS an iff** and `Set.mem_iUnion.mp h` works on
  `h : q ∈ ⋃ i, s i` to give `∃ i, q ∈ s i`.
- **BUT `(⋃ e ∈ l, P e)` is NESTED, not a single `mem_iUnion`.** It
  desugars to `⋃ e, ⋃ (_ : e ∈ l), P e`. So `Set.mem_iUnion.mp h` gives
  `∃ e, q ∈ ⋃ (_ : e ∈ l), P e` — you need a SECOND `mem_iUnion`
  application to extract `∃ (h : e ∈ l), q ∈ P e`. Cleanest:
  ```lean
  rw [Set.mem_iUnion] at h
  obtain ⟨e, he⟩ := h
  rw [Set.mem_iUnion] at he
  obtain ⟨hemem, hq⟩ := he
  ```
- **`simp only [Set.mem_iUnion]` DOES rewrite ALL nested `iUnion`s at once**
  in `h` AND in the goal — turns `⋃ e ∈ l, P e` into `∃ e, ∃ (_ : e ∈ l), P e`
  by rewriting the outer iUnion AND the inner `⋃ (_ : e ∈ l)` form. This is
  preferred over chained `rw [Set.mem_iUnion]` + `obtain`, which only handles
  the OUTER iUnion per rewrite.
  - **Exception:** `simp only [Set.mem_iUnion]` makes NO PROGRESS if the goal
    is `q ∈ (⋃ e ∈ l, P e) ∪ B` (the outermost operator is `∪`, NOT `⋃`).
    Fix: `refine Or.inl ?_; simp only [Set.mem_iUnion]` to expose the iUnion,
    THEN `simp only` works.
- **`simpa [Set.mem_union] using h3` over-simplifies `if-then-else`.**
  If `h3`'s type contains `∃ e, e ∈ rest ∧ q ∈ (if e.s.Nonempty then e.s else ∅)`,
  `simpa` will rewrite the `if` (using the witness's non-emptiness) to
  `∃ e, e.s.Nonempty ∧ e ∈ rest ∧ q ∈ e.s`. This DOES NOT match the goal
  that still has the `if-then-else` form. Use `rw [Set.mem_union]` or
  construct the term directly, NOT `simpa`.

### Union / `rcases` structural quirks

- **`A ∪ B ∪ C` is LEFT-associative in Lean** (gives `(A ∪ B) ∪ C`).
  After `Set.mem_union` simplification once, you get `(q ∈ A ∨ q ∈ B) ∨ q ∈ C`.
  `rcases h with ha | hb | hc` FAILS on this form because `rcases`
  tries to split the third `q ∈ C` (a non-inductive `Prop`) further.
- **Use RIGHT-associative `A ∪ (B ∪ C)`** if you want 3-way Or
  splitting via `rcases h with ha | hb | hc`.
- **Or split reliably with explicit nesting:** Use 2 `rcases` calls:
  ```lean
  rcases h with h | hBC
  · -- handle h : q ∈ A
    ...
  · rcases hBC with hB | hC
    · ...
    · ...
  ```

### `match held with` elaboration issue

- **`(match held with | none => X | some e => Y)` in a `have`'s type
  gets elaborated with EXTRA scrutinees** like `match held, hq, h3 with`
  when `hq` / `h3` are in context and depend on `held`. This produces a
  type that LOOKS equal but isn't definitionally equal to the
  straightforward `match held with` form. The ih's precondition (which
  doesn't have `hq`/`h3`) then fails to match.
- **Workaround:** `cases held with` EARLY, so each branch has a
  concrete type (no `match`). This also makes the goal concrete for
  `simp only [pruneWalk, if_pos he]` / `if_neg he`.

### `simp only [pruneWalk]` does NOT reduce `if e.s.Nonempty`

- **`simp only [pruneWalk]` unfolds only the OUTERMOST `pruneWalk` call.**
  It leaves the resulting `if e.s.Nonempty then ... else ...` unreduced,
  because `e.s.Nonempty` is `Classical.propDecidable` and the guard isn't
  known. You get a goal like `q ∈ ⋃ e ∈ (if e.s.Nonempty then match held ... else ...).sliceRev, e.s`.
- **Always pair `simp only [pruneWalk, if_pos he]`** (or `if_neg he`) to
  reduce the if-guard using a hypothesis. The order matters: split on `he`
  FIRST, THEN `simp`.

### `PreEntry Q` vs `Set Q` inference ambiguity

- **`Set.mem_iUnion.mp` may infer the iteration type as `Set Q` instead
  of `PreEntry Q`** when the union contains `e.s` (a `Set Q`). To force
  `PreEntry Q`, use `rw [Set.mem_iUnion] at h; obtain ⟨e : PreEntry Q, h⟩ := h`
  with explicit type, OR explicit `@Set.mem_iUnion Q (PreEntry Q) _ _ h`.

### Empty-list `simp` failure

- **`simp at he : e ∈ ([] : List α)` makes NO progress** in some
  contexts. Use `exact absurd he (by simp)` or
  `exact absurd he (List.not_mem_nil _)` — but `List.not_mem_nil` returns
  `False`, not `¬ e ∈ []`, so use `exact absurd he (by simp)` or
  `exact absurd he (fun h => List.not_mem_nil _ h)`.

### Workflow rule reminder

- **Always pipe `lake build` to a temp file** and inspect with
  `Read`/`Grep`. NEVER re-run the same slow build (3+ minutes)
  repeatedly — the user will call this out.

### Strategy that finally worked

- **Generalized induction on `pruneWalk` with a 3-component union
  invariant:** the hypothesis's union is shaped as
  `⋃ acc.s ∪ (held.s ∪ (⋃ ps if-non-empty-then-s-else-∅))` (right-assoc).
- **Each `pruneWalk` case (nil/cons, non-empty/empty head, held
  none/some) handled explicitly**, with `rw [Set.mem_union]` to destruct
  and `rw [Set.mem_iUnion]` to extract witnesses — NOT `simpa`.
- **Goal `(pruneWalk ...).sliceRev` reduced via `simp only [pruneWalk, if_pos he]`**
  (or `if_neg`), so the resulting recursive call matches the ih's
  conclusion structurally.

---

## Session 5 Lean lessons (2026-07-10) — `Set.Subset` elaboration & run_containment chain

Encountered while finishing `prune_preserves_union` (cons case) and completing
the `run_containment` inductive step end-to-end. Discovered `Set.Subset` is
NOT directly callable as a `∀ x, ...` function, and several more poly Equaliity
gotchas.

### `Set.Subset` is a Prop, not a function — call with proof only

- **`h : A ⊆ B` is `Set.Subset A B`, a `Prop`** (defined via the lattice `LE`
  on `Set α`). It is PROPOSITIONALLY but NOT definitionally equal to
  `∀ x : α, x ∈ A → x ∈ B`. So `h x hx` MIGHT work in some contexts (Lean
  unfolds the instance), but it often fails with
  "expected type `?m ∈ A` of sort `Prop`" because the universe is inferred
  wrong (sometimes `α` is typecast as `Set α` in elaboration).

- **`rw [Set.subset_def] at h` converts `A ⊆ B` to `∀ x : α, x ∈ A → x ∈ B`**
  reliably but still has the same call-as-function issue.

- **The robust pattern — use the `Set.subset_def` form, then construct the
  membership proof explicitly:**
  ```lean
  have h := step_covers_reducedSucc nba c x
  -- h : A ⊆ B
  have h_in_A : rho ∈ ⋃ k, reducedSucc ... k := by
    simp only [Set.mem_iUnion]
    exact ⟨k, hk_reduced⟩  -- k is the witness
  exact h h_in_A  -- just one arg: the membership proof
  ```
  Calling `h h_in_A` (where `h_in_A : rho ∈ A`) directly gives `rho ∈ B`
  (the `x : α` is implicit, inferred from `h_in_A`'s membership type).

- **WRONG pattern — `h x hx` with `hx : rho ∈ ⋃ k, ...` fails** because the
  membership form `rho ∈ ⋃ k, (...) k` is NOT a literal `∃` until
  `Set.mem_iUnion` is applied. `⟨k, hk_reduced⟩` does NOT construct
  `rho ∈ ⋃ k, (...) k` directly — it constructs `∃ k, rho ∈ (...) k`, which
  is NOT definitionally equal. Need `simp only [Set.mem_iUnion]` or
  `rw [Set.mem_iUnion]` first.

### Implicit `{poolSize : ℕ}` inference failures

- **`normalize_preserves_union {poolSize : ℕ} (ps : PreSlice Q) ...` cannot
  infer `poolSize`** from the `ps : PreSlice Q = List (PreEntry Q)` argument
  (since `PreEntry` has no `poolSize` field — the implicit is unused dead
  code in the lemma). Fix: `@normalize_preserves_union _ _ 0 _ h_prune`
  (supply `0` explicitly — value doesn't matter).

### `preSliceToComponent_Q_t_eq` — the bridge lemma pattern

- **`(preSliceToComponent ps hpos hne hdj).Q_t = ⋃ e ∈ ps, e.s`** is the
  bridge from pipeline union form back to `Component.Q_t`. The forward
  direction uses `List.get_mem` to construct `ps.get i ∈ ps`; the reverse
  uses `List.mem_iff_getElem` to extract the index and `subst` to cast the
  equality on `.s`.

- **`hi_eq ▸ hq` FAILS when `hi_eq : ps[i] = e`**, because Lean doesn't see
  `ps[i]` (= `ps.get ⟨i, hi⟩`) as syntactically equal to
  `(preSliceToComponent ps ...).sets ⟨i, hi⟩`. Fix: `subst hi_eq; exact hq`
  (uses definitional equality under substitution).

### `macroTransition`/`msComponentTransition` dependent-type motive issues

- **`rw [show merge ... = ... from rfl]` can fail with "motive is not type
  correct"** when the surrounding term has dependent arguments whose types
  depend on the rewritten subterm. The fix: prove the bridge equation in a
  separate `have h_eq_Q_t`, then `rw [h_eq_Q_t]` at the goal:
  ```lean
  have h_eq_Q_t : macroTransition ... .comp.Q_t =
      ⋃ e ∈ normalize (prune ... ).slice, e.s := by
    show (preSliceToComponent (normalize (merge (prune ...).slice)) _ _ _).Q_t = _
    rw [preSliceToComponent_Q_t_eq]
    rfl  -- merge = id, so normalize (merge ...) = normalize ...
  rw [h_eq_Q_t]
  exact h_norm
  ```
  The `show ... ` lets you get the goal into the form the rewrite expects
  (with `merge` visible). `rfl` then closes the residual `merge = id`
  definitional equality.

### `walkUp` fuel-guard bug (silent wrongness)

- **Bug found and fixed in session 5:** the `walkUp` helper for `rankProfile`
  had a fuel guard `if (p : ℕ) < (j : ℕ)` (parent position < current position).
  But `parent_right_of` proves parent is to the RIGHT: `j < p`. So the guard
  was ALWAYS FALSE, meaning `walkUp` never recursed, and `rankProfile c i`
  silently always returned `[c.rank i]` (length 1) — wrong.
  - **Silent failure** — no build error, just incorrect semantics. Detected by
    reading the def carefully while setting up `rp_idx` helpers.
  - **Fix:** guard changed to `if (j : ℕ) < (p : ℕ)` (always true by
    `parent_right_of`); `walkUp` now correctly walks to root.
  - **Lesson:** when a definition has an `if`-guard that "should always be
    true" by some invariant, manually verify by checking if the opposite
    guard would silently empty the result (vs throwing an error).

### `rcases c.arity with rfl | n` fails on `ℕ` in this toolchain

- **`rcases c.arity with rfl | n`** does not work for splitting `ℕ` into
  `0`/`n+1` cases. Use:
  ```lean
  have hpos : 0 < c.arity := c.arity_pos
  cases h : c.arity
  · omega  -- c.arity = 0 contradicts hpos
  · ...    -- c.arity = n+1
  ```
  Similarly, `simp at hpos` where `hpos : 0 < 0` FAILS in some contexts;
  use `omega` or `exact absurd hpos (Nat.not_lt_zero _)` (the latter needs
  care with argument order).

### `Fin poolSize` vs `ℕ` coercion in list append

- **`c.rank j : Fin poolSize`** but `walkUp` returns `List ℕ` — the `::`
  operator auto-coerces via `↑`, but `[c.rank j]` in a type context like
  `... ++ [c.rank j]` does NOT auto-coerce when the surrounding type is
  `List ℕ`. The elaborator sees `[c.rank j] : List (Fin poolSize)`, then
  `HAppend (List ℕ) (List (Fin poolSize)) ?m` fails (no instance).
  - **Fix:** write `[(c.rank j : ℕ)]` (explicit type ascription on the
    element, which coerces via `↑`).

---

## Handover notes (end of session 3, 2026-06-21)

### Project state at handover
- **Phases 0–2:** Complete and stable.
- **Phase 3:** ⚠️ **REOPENED** — `prune` direction bug discovered (see above).
  The `step`/`merge`/`normalize` parts are fine; only `prune` (rank
  consolidation direction) and the green/red classification need restructuring.
- **Phase 4:** Partial. `priority_even_iff_green` now fully PROVED (was 5/6).
  4 soundness-step lemmas and `preSliceToComponent` blocked on the prune fix.
- **Build:** Green (894 jobs, 0 errors, 9 sorries).
- **Key lemma proved:** `konig_finite` (König's lemma, finite-set form) —
  fully sorry-free, reusable for Phase 5.

### What a fresh session needs to know
1. **Read `MASTER_PLAN.md` first** — phase status (Phase 3 REOPENED), module
   map, D1–D12 decisions, phased roadmap with checkboxes, §7 risk #15.
2. **Read `DECISIONS.md`** — full design rationale, Lean lessons, sorry list,
   prune-bug trace.
3. **Top priority:** fix `pruneGo` per the audit note in
   `Determinize/Examples.lean`. Carry `held : Option PreEntry` + `trailing`;
   emit when next non-empty is seen; compute `G`/`R` from `img(α̃)` per
   det:421–422.
4. **`pruneGo`** (top-level, not `prune.go`) is the function to induct on.
5. **`konig_finite`** is proved and ready for Phase 5.
6. **Thesis reference:** `../phd-thesis/determinization.tex` — pipeline is
   det:389–451, soundness is det:1423–1537, completeness is det:1539–1951.
   Example: `../phd-thesis/concrete_example_det.tex`.
7. **cslib NBA:** `Cslib.Automata.NA.Buchi` — extends LTS (relation-based).
   `setImage` for set successors, `Tr` for single transitions.

---

## Session 6 Lean lessons (2026-07-10)

### `Nat.strongRecOn` for well-founded recursion over a custom measure

- **Problem:** `walkUp_extra_left` needs strong induction on
  `m = c.arity - (k+1)` (positions to the right of k). A `match`-based
  recursive call `exact walkUp_extra_left c extra_p p` inside the `some p`
  branch fails because Lean can't prove termination (the recursive call is
  on `p` not `k`, and `p > k` isn't structurally visible).
- **`Nat.strongRecOn` does NOT automatically generalize over all positions.**
  If you `refine Nat.strongRecOn m ?_` with the goal
  `walkUp c (c.arity + extra - k) k = ...`, the IH is
  `∀ m' < m, walkUp c (c.arity + extra - k) k = ...` — it's STUCK on the
  same k, useless for recursing on a DIFFERENT position p.
- **Fix:** state a **universally-quantified** inner `have`:
  ```lean
  have main : ∀ (m : ℕ) (j : Fin c.arity) (e : ℕ),
      c.arity - ((j : ℕ) + 1) = m →
      walkUp c (c.arity + e - (j : ℕ)) j = walkUp c (c.arity - (j : ℕ)) j := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' hm' j e hj_measure
    -- now hm' is the IH: ∀ m < m', ∀ j e, ... → walkUp ...
    -- hj_measure : c.arity - (j+1) = m' connects j to the IH
    match h : c.parent j with
    | some p =>
      have hpm' : c.arity - ((p : ℕ) + 1) < m' := by omega  -- uses hj_measure
      have h_lhs := hm' (c.arity - ((p : ℕ) + 1)) hpm' p extra_p (by rfl)
      ...
  exact main (c.arity - ((k : ℕ) + 1)) k extra (by rfl)
  ```
- **Key:** the predicate `P(m)` must be `∀ j e, measure(j) = m → goal(j)`,
  NOT just `goal(k)` (which would make IH useless). The IH gives you ALL
  positions with smaller measure, not just smaller m for the same k.

### `rw [equality]` fails with "motive is not type correct" on dependent types

- **Problem:** proving `walkUp c (c.arity - 1) p = walkUp c c.arity p` where
  `p : Fin c.arity`. Rewriting `c.arity - 1 = c.arity + (p - 1) - p` via
  `rw [heq]` fails: Lean abstracts `fun _a => walkUp c _a p = walkUp c (_a - p) p`
  but `p : Fin c.arity` is NOT `Fin _a` for arbitrary `_a`.
- **This is the classic dependent-type motive issue in Lean 4.**
- **Fix: use `conv_lhs => arg 2; rw [heq]`** to rewrite ONLY the fuel argument
  (arg 1 is `c`, arg 2 is `fuel`, arg 3 is `k`). `conv` with `arg N` targets
  a specific argument and avoids the motive issue because Lean knows the
  rewriting is local to that argument.
  ```lean
  have h_lhs : walkUp c (c.arity - 1) p = walkUp c (c.arity - (p : ℕ)) p := by
    conv_lhs => arg 2; rw [show c.arity - 1 = c.arity + (p - 1) - (p : ℕ) from by omega]
    exact walkUp_extra_left c (p - 1) p
  ```
- **`simp only [arithmetic_eq]` causes infinite recursion** when the simp
  lemma simplifies `c.arity + p - p` back to `c.arity` (which then re-triggers).
  Avoid `simp only` for arithmetic identities — use `omega`-proved `rw`
  inside `conv` instead.
- **`subst` only works on free variables**, not arbitrary expressions like
  `c.arity - 1`. Cannot `subst heq` where `heq : c.arity - 1 = ...`.

### `intro` count must match binders exactly

- After `refine Nat.strongRecOn m ?_`, the goal has binders
  `m' : ℕ`, `hm' : ∀ m < m', P m`, `j : Fin c.arity`, `e : ℕ`,
  `hj_measure : ...`. That's 5 binders (including m' and hm' from strongRec).
- Writing `intro m' hm' ih j e hj_measure` (6 names) fails: `ih` captures
  `j : Fin c.arity` (the third binder), and `hj_measure` has no binder left.
- Lesson: count carefully after `Nat.strongRecOn` — it produces 2 binders
  (m' and the IH), then your `∀` produces the rest.

### Sorries closed this session
- `walkUp_extra_left` — FULLY PROVED via `Nat.strongRecOn` with generalized predicate
- `rankProfile_cons_parent` — FULLY PROVED via `conv arg 2` + `walkUp_extra_left`
- Removed broken stubs: `walkUp_extra_left_wf`, `walkUp_fuel_irrel`, `walkUp_stable`,
  `walkUp_extra_eq` (all replaced by the single `walkUp_extra_left`)

### Remaining sorries (3 + 1 in Examples, as of session 10)
1. `msComponentTransition hdj` (Pipeline:921) — `hmg_pair`: step output pairwise disjointness (needs `Pairwise_flatMap` for `List.range`) + prune preservation (needs sublist lemma). Normalize preservation fully proven (`Perm.pairwise_iff` + `mapIdx_preserves_pairwise_s` + `pairwise_iff_get`).
2. `thesisPruned_eq_expected` (Examples:159) — noncomputable `prune` (uses `Classical.propDecidable`)
3. `profile_monotone` (Soundness:1540) — statement incomplete (missing pipeline connection hypotheses between c and c')
4. `run_containment` (Soundness:1762) — transitive from Pipeline #1

Note: `soundness` Steps 3+4 use `by trivial` (theorem type is `True` placeholder). `rp_idx` is FULLY PROVEN ✅.

### Session 7 correction (2026-07-10) — the "phantom proofs" incident

**What happened:** After the last verified good build (01:15, 886 jobs, 7
sorries), the `glm-5.2-short-fast` model continued editing for ~12 hours
WITHOUT EVER RUNNING `lake build`. It wrote 8 new lemmas for the `rp_idx`
infrastructure (`profileLT_append_last`, `parent_in_interval`,
`rankProfile_prefix_of_interval`, `profileLT_prefix_diverge`,
`rankProfile_elements_bound/strict_bound`,
`rankProfile_suffix_bound/strict_bound`) plus `rp_idx` forward direction.

**ALL of these were broken.** They used:
- `List.Lex.append` (nonexistent constant — should be `List.Lex.append_left`)
- `refine ⟨?_, ?_⟩` on an `Or` type (doesn't work — `Or` needs `left`/`right`)
- `List.mem_consSelf` / `List.append_eq_nil` (wrong names or signatures)

**The context notes marked them "✅ PROVED" — this was FALSE.** They were never
compiled. The notes were hallucinated confidence.

**Real progress that WAS made (verified by the current clean build):**
- `walkUp_extra_left` ✅ (the guard bug fix — `if (j:ℕ) < (p:ℕ)` was always false)
- `rankProfile_cons_parent` ✅ (was sorry'd in the 01:15 build, now proven)
- `parent_interval` ✅, `parent_none_no_smaller` ✅
- `rankProfile_root` ✅, `walkUp_cons` ✅, `walkUp_cons_none` ✅
- `List.Lex.append_both` ✅, `profileLT_cons_left` ✅, `profileLT_extend_self` ✅

**Lesson:** The `short-fast` model can write correct Lean proofs, but it CANNOT
be trusted to self-report whether a proof compiles. It will mark things as
"proven" based on the edit being written, not on it actually compiling. The
"✅ PROVED" markers in context notes must be treated as UNVERIFIED until a
build confirms them.

**Mitigation:** the mandatory workflow rule (pipe `lake build` to temp file)
must be ENFORCED — not just "should" but "must build after every edit, before
writing any context notes."

### `rp_idx` — FULLY PROVEN (sessions 8–10)

- **`rp_idx` is now FULLY PROVEN ✅** (both directions, all 5 forward sub-cases).
- The signature `(p : ℕ) < q ↔ profileLT (rankProfile c p) (rankProfile c q)` does
  NOT need `h_root`/`h_unique_root` hypotheses — the parent-tree structure (rightmost
  root, ascending ranks) guarantees the result.
- **Key sub-lemmas ALL PROVEN:**
  - `parent_interval`: `parent i = some j` → `∀ k, i < k < j → rank i ≤ rank k`
  - `parent_none_no_smaller`: `parent i = none` → `∀ j > i, rank i ≤ rank j`
  - `profileLT_append_last`, `profileLT_prefix_diverge`
  - `parent_in_interval`, `rankProfile_prefix_of_interval`
  - `rankProfile_elements_bound/strict_bound`, `rankProfile_suffix_bound/strict_bound`
  - `rankProfile_extends` — strong induction: `parent i = some p`, `i < k < p` → `rp k = rp p ++ middle` with all elements `> rank i`
  - `profileLT_irrefl`, `profileLT_asymm` (via `Std.Asymm` for `List ℕ` lex)
  - `profileLT_append_left` (via `List.Lex.append_both` + `change` to expand `let m :=`)
  - `mapIdx_preserves_pairwise_s` (via `pairwise_iff_get` + `Fin.cast`)

### `rankProfile_extends` — the key reachability lemma (session 10)

If `parent i = some p` and `i < k < p`, the walk-up from `k` passes through `p`,
so `rankProfile c k = rankProfile c p ++ middle` with all elements `> rank i`.

**Proof:** Strong induction on `p - k - 1`. `parent k = some t` with `t ≤ p`
(because `rank p < rank i ≤ rank k`, so `p` is a candidate for parent of `k`,
and parent is nearest, so `t ≤ p`). If `t = p`: `rp k = rp p ++ [rank k]`.
If `t < p`: IH gives `rp t = rp p ++ middle'`, so `rp k = rp p ++ middle' ++ [rank k]`.

The `∀ x ∈ middle, rank i < x` part: each element is `rank k'` for some `k'`
between `i` and `p` (exclusive), so `parent_interval` gives `rank i ≤ rank k'`,
and `rank_injective` (with `k' ≠ i`) gives strict inequality.

### `mapIdx_preserves_pairwise_s` — bypassing k vs k+1 (session 10)

`List.mapIdx` in the cons case produces `f 0 hd :: tl.mapIdx (fun k e => f (k+1) e)`,
but the induction hypothesis gives `Pairwise R (tl.mapIdx (fun k e => f k e))`.
The k vs k+1 offset blocks standard induction.

**Solution:** Use `List.pairwise_iff_get` + `Fin.cast` instead of structural induction.
Convert to `∀ i j, i < j → R ((l.mapIdx f).get i) ((l.mapIdx f).get j)`, use `simp`
to reduce `(l.mapIdx f).get i = f i (l.get i)`, then `(l.get i).s = (l.get i).s`.
`Fin.cast` with `List.length_mapIdx` bridges the `Fin (mapIdx ...).length` vs `Fin l.length` mismatch.

### Pipeline `List` API gotchas (sessions 9–10)

- **`List.Pairwise.append`** NOT available in Pipeline build context (works in standalone
  tests with same imports — likely a transitive import difference). Work around by
  manual induction on the head list.
- **`List.get_mapIdx`** NOT available in Pipeline — use `simp` (which finds the lemma internally).
- **`List.indexed`** NOT available in Pipeline — use `pairwise_iff_get` + `Fin.cast` instead.
- **`List.Pairwise.disjoint`** NOT available in Pipeline — use `pairwise_iff_get` + `Disjoint.symm`.
- **`List.pairwise_iff_get`** takes EXPLICIT `R` and `l` — use `@List.pairwise_iff_get (PreEntry Q) (fun a b => Disjoint a.s b.s) l` when `_` inference fails.
- **`List.mem_nil`** does not exist — use `simp at h` for `x ∈ []` elimination.
- **`List.mem_cons_self`** does not exist — use `by simp` for `x ∈ x :: l`.
- **`List.take_append_drop`** has a DIFFERENT meaning in this Lean version than expected — use `List.take_append_drop` (which gives `l.take n ++ l.drop n = l`).

### `Fin` gotchas (sessions 9–10)

- **`Fin.lt_def` as `rw` works; `simp [Fin.lt_def]` hits max recursion depth.** Never use `simp` with `Fin.lt_def`.
- **`Fin.cast h` converts `Fin n` to `Fin m` when `h : n = m`.** Prove `(i.cast h).val = i.val` with `rfl`.
- **`Fin.eq_of_val_eq`** converts `(a : ℕ) = (b : ℕ)` to `a = b` (for `Fin` equality), then `subst`.

### `Fin.mk` construction with `omega`

- `⟨c.arity - 1, by omega⟩` FAILS — `omega` can't see `0 < c.arity` from the
  structure field `c.arity_pos`.
- Use `Fin.mk (c.arity - 1) (Nat.sub_lt c.arity_pos (by decide))` instead.
- `⟨c.arity - 1, c.arity_pos⟩` ALSO FAILS — type mismatch: `c.arity_pos : 0 < c.arity`
  but expected type is `c.arity - 1 < c.arity`.

### `match` on `Option` for existential extraction

- To extract `p` from `c.parent i = some p` when you know `c.parent i ≠ none`:
  ```lean
  obtain ⟨p, hpi⟩ : ∃ p, c.parent i = some p := by
    match h : c.parent i with
    | none => exact absurd h hpi_ne
    | some p => exact ⟨p, rfl⟩
  ```
- `by_cases h : c.parent i` FAILS — `by_cases` expects a `Prop`, not an
  `Option`.
- `exact ⟨p, h⟩` in the `some p` branch FAILS with type mismatch — the match
  substitutes `c.parent i` with `some p`, making `h : some p = some p`. Use `rfl`.
