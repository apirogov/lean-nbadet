# Decisions Log (LeanNbadet)

> **Workflow rule (mandatory, read first):** always pipe `lake build` output to
> a temp file and inspect with `Grep`/`Read`. NEVER re-run the same slow build
> command repeatedly. Builds take 3+ minutes.
> ```bash
> lake build LeanNbadet.Determinize.Correctness.Soundness 2>&1 | tee /tmp/build_check.log
> grep -c "error:" /tmp/build_check.log
> grep -c "uses .sorry." /tmp/build_check.log
> ```

Design decisions (D1–D12) match `MASTER_PLAN.md` §3. Lean lessons are organized
by category: what works, what doesn't, and patterns that save time.

---

## Design decisions (D0–D12)

**D0-infrastructure:** cslib = pinned git dep `@ 87c249d`. Project renamed to `lean-nbadet`.

**D1:** Transition-based DPA primary (priority per transition, det:428).
**D2:** Fix `min-even` parity as a `def` with lemma linking to `2k/2k−1`.
**D3 (dropped):** No NBA completeness preprocessing — cslib's NA is relation-based, partiality inherent.
**D4/D11:** Unified `MacroState` (Option B) — generalized type from Phase 2, basic = degenerate case.
**D5:** Root invariant `α(n)=1` as proof-field; `normalize` proves it each step. **⚠️ UNDER REVIEW:** the flat `normalize` (sort by rank) does NOT preserve the rank tree — see `REFACTOR_PLAN.md`. The tree-preserving `normalize'` is the correct reading of det:434–443.
**D6:** Pairwise-distinct fresh ranks for `step` left children (proof variant, not literal `n+1`). **⚠️ UNDER REVIEW:** may also need to change to `parent_rank + 1` (det:1991, Safra-tree variant) if `normalize'`'s order-respecting rerank of fresh ranks doesn't yield the thesis's rank-tree structure. Investigate in REFACTOR_PLAN Phase R4.
**D7:** `merge = identity` (Muller–Schupp canonical); choice-independence theorem later.
**D8:** Executable core (`step`/`prune`/`normalize` are real `def`s for `#eval` auditability).
**D9:** König's lemma from Mathlib (`konig_finite` ✅ proved, reusable).
**D10:** cslib read-only — missing notions defined in `LeanNbadet`.
**D12:** Gentle pedagogy — Lean explained in Haskell terms.

**Risk #14:** relocate-rank-profile lemma (opt:299-302) — asserted in thesis, not proved. Required proof task for Phase 7.

---

## Sorry tracker (0 in Soundness, 1 in Examples, as of session 11)

> **⚠️ Caveat:** "0 sorries in Soundness.lean" is technically true but the
> top-level `soundness` theorem is a `True` placeholder, and `hmono` is **false**
> in the current flat model (see `HONEST_PLAN.md` BLOCKER, `REFACTOR_PLAN.md`).
> `step3_4_combined` is sorry-free but takes `hsingleton`/`hmono`/`hfrozen` as
> **hypotheses**, several of which are false in the flat model. So "sorry-free"
> ≠ "soundness proven" here. The refactor (R0–R10) is the path to a real proof.

| # | Location | What | Status |
|---|---|---|---|
| 1 | ~~Soundness~~ | ~~`profile_monotone`~~ | **FULLY PROVEN** ✅ (session 11). Within-component version: `profile_monotone` takes positions `j ≤ i` and uses `idxOf` uniqueness → `rankProfileOf` reduction → `rp_idx` + `profileLEk_of_profileLT`. (Model-independent; survives the refactor.) |
| 2 | Examples:163 | `thesisPruned_eq_expected` — noncomputable `prune` | `Classical.propDecidable` blocks `decide`/`native_decide`. Needs Finset-based pipeline or manual unfolding. |

**Soundness.lean: 0 sorries in code, but `soundness : True` (stub) and `hmono` FALSE in flat model** ⚠️.
**Pipeline.lean: 0 sorries, but flat-model lemmas marked OBSOLETE** (see `REFACTOR_PLAN.md` inventory).
**MacroState.lean: FULLY SORRY-FREE** ✅.

### Key lemmas proven in session 11

- **`profileLEk_of_profileLT`** (Soundness:1748) — k-cut monotonicity, both cases:
  - Case 1 (lex less): `profileLEk_of_lex_aux` via strong induction on `min(a.length, b.length)`, using `lex_cons_heads` to extract head relation, `kcut_cons_of_lt/ge` for kcut-on-cons, `profileLT_cons_iff` for cons-invariance.
  - Case 2 (prefix extension): structural helpers `kcut_eq_self_of_all_lt`, `kcut_append_eq_of_boundary`, `kcut_append_extends_of_no_boundary`, `profileLT_strict_extend`.
- **`profile_monotone`** (Soundness:1848) — within-component position → profileLEk:
  - Proves `idxOf q = some i` from `q ∈ c.sets i` + uniqueness.
  - Reduces `rankProfileOf` to `rankProfile` via `idxOf`.
  - Uses `rp_idx.mp` + `profileLEk_of_profileLT` for `j < i` case; `Fin.eq_of_val_eq` for `j = i` case.

---

## Lean lessons: what does NOT work

### Pipeline `List` API gaps (sessions 9–10)

These lemmas work in standalone tests with `import Mathlib` but are NOT available
in `Pipeline.lean` (likely missing transitive import):

- **`List.Pairwise.append`** — not found. Work around by manual induction on head list.
- **`List.Pairwise.disjoint`** — not found. Use `List.pairwise_iff_get` + `Disjoint.symm`.
- **`List.get_mapIdx`** — not found. Use `simp` (which finds the lemma internally).
- **`List.indexed`** — not found. Use `pairwise_iff_get` + `Fin.cast` instead.
- **`List.mem_cons_self`** — does not exist. Use `by simp` for `x ∈ x :: l`.
- **`List.mem_nil`** — does not exist. Use `simp at h` for `x ∈ []`.
- **`List.take_of_length_le`** — does not exist. Use `List.take_eq_self_iff`.

### `profileLT` definition gotcha

- **`unfold profileLT` creates `let m := min ...` bindings that BLOCK `rw`.**
  The `let` binding prevents `rw` from matching subterms.
  - **Fix:** use `change` to expand the `let m :=` into the full expression,
    then `rw` works on the expanded form. Or use `right`/`left` + `show`.

### `Fin` pitfalls

- **`simp [Fin.lt_def]` hits max recursion depth.** NEVER use `simp` with `Fin.lt_def`.
  Use `rw [Fin.lt_def]` instead (works fine as a rewrite, not as a simp lemma).
- **`Fin.cast h` converts `Fin n` to `Fin m` when `h : n = m`.**
  Prove `(i.cast h).val = i.val` with `rfl`. Use this to bridge Fin type mismatches
  (e.g., `Fin (mapIdx ...).length` vs `Fin l.length`).
- **`⟨c.arity - 1, by omega⟩` FAILS** — `omega` can't see `0 < c.arity` from structure field.
  Use `Fin.mk (c.arity - 1) (Nat.sub_lt c.arity_pos (by decide))`.
- **`Fin.eq_of_val_eq`** converts `(a : ℕ) = (b : ℕ)` to `a = b` for Fin equality, then `subst`.

### `omega` limitations

- **`omega` is linear-only** — no products of variables, no exponentiation.
  Use `Nat.add_mul`, `Nat.mul_le_mul_right`, `Nat.pow_succ` etc. for nonlinear goals.
- **`omega` can't handle `(a ++ suffix).length`** — use `simp only [List.length_append]` before `omega`.
- **`omega` can't handle `min` in if-then-else form** — use `Nat.le_min.mpr` or `simp [min_eq_left hle]` before `omega`.
- **`Nat.le_min` is an iff, not a function** — use `Nat.le_min.mpr ⟨h1, h2⟩` for `a ≤ min b c`.
- **`ring` / `ring_nf` / `nlinarith` NOT available** in this build configuration.

### `Option` / `Classical.choose` patterns

- **`Option.ne_none_iff_exists.mp hpar` gives `∃ r, some r = c.parent a` (backwards!)** — use `.symm`.
- **`by_cases h : c.parent i` FAILS** — `by_cases` expects a `Prop`, not an `Option`.
  Use `by_cases h : c.parent i = none` instead.
- **`Function.Injective` contrapositive:** `c.rank_injective : c.rank a = c.rank b → a = b`.
  For `c.rank k ≠ c.rank i` from `k ≠ i`: `fun h => hne (c.rank_injective h)`.

### `Set` algebra quirks

- **`Set.mem_union.mp` does NOT exist** — `Set.mem_union` takes explicit args. Use `(Set.mem_union _ _ _).mp h` or `rw [Set.mem_union]`.
- **`Set.Subset` is a `Prop`**, not `∀ x, ...`. Use `have h_in : q ∈ A := ...; exact h_subset h_in`.
- **`simp only [Set.mem_iUnion]` rewrites ALL nested `iUnion`s at once** — preferred over chained `rw`.
- **`A ∪ B ∪ C` is LEFT-associative** — `rcases h with ha | hb | hc` FAILS. Use 2 `rcases` calls.
- **Implicit `{poolSize : ℕ}` may not infer** from `PreSlice Q` — supply explicitly with `@`.

### Dependent-type `rw` issues

- **`rw [equality] at goal` fails with "motive is not type correct"** when the goal has
  `Fin n` terms and the rewrite changes `n`. Fix: use `conv_lhs => arg N; rw [...]` to
  target a specific argument, or use `Fin.cast` to bridge type mismatch.
- **`subst` only works on free variables**, not expressions like `c.arity - 1`.
- **`rw [...] at h` can fail on `let`-chains** — use `change ... at h` first.

### Computability

- **`Set.Nonempty` is not decidable for arbitrary `Set Q`** even with `Fintype Q`.
  `attribute [local instance] Classical.propDecidable` makes `if` guards compile but
  forces `noncomputable def`.
- **`native_decide` FAILS on `noncomputable` functions** (e.g., `prune`).

### `List.Lex` and dependent matching (session 11)

- **`rcases hlex with _ | hrel | hcons` FAILS** when `hlex : Lex R (a₀ :: ...) (b₀ :: ...)`
  with `a₀ ≠ b₀` as separate free variables — Lean's dependent pattern matching can't
  unify the `cons` constructor's same-head requirement.
  - **Fix:** use a helper lemma `lex_cons_heads` that extracts `h₁ < h₂ ∨ h₁ = h₂`
    via `cases h with | rel hr => ... | cons hc => ...`, then case-split with `omega`.
- **`List.lex_cons_iff`** requires `[Std.Irrefl r]` — available for `(· < ·)` on `ℕ`.
- **`List.take_succ` is deprecated** — use `List.take_add_one` (produces `take n l ++ l[n]?.toList`).
  BUT `take (n+1) (x :: l)` is defeq to `x :: take n l` — use `rfl` for this reduction.
  For general `m ≥ 1`, use `rw [← Nat.sub_add_cancel hm_pos]` to turn `m` into `(m-1)+1`.
- **`if_pos`/`if_neg` on Bool conditions:** `List.takeWhile_cons` produces `if (p x = true)`.
  `if_pos hpx` with `hpx : p x = true` works. `if_neg` needs `¬ (p x = true)`, NOT `p x = false`.
  Use `by_cases h : p x = true` (gives `¬ (h = true)` in negative branch), not `by_cases h : p x = false`.

### `List.takeWhile`/`List.dropWhile` API (session 11)

- **`import Mathlib.Data.List.TakeWhile`** is REQUIRED — not transitively imported by Pipeline.
  Provides: `List.takeWhile_eq_self_iff`, `List.dropWhile_eq_nil_iff`, `List.mem_takeWhile_imp`.
- **`@List.takeWhile_prefix`** has implicit `l` — call as `@List.takeWhile_prefix ℕ l p`.
- **`List.IsPrefix` is a `def`** (`∃ t, l₁ ++ t = l₂`), not an inductive — `rcases h_prefix with ⟨t, ht⟩`.
- **`List.isEmpty_eq_true_iff`** does NOT exist — define a private helper via `cases l`.

---

## Lean lessons: what DOES work

### Key proof patterns that succeeded

**`pairwise_iff_get` + `Fin.cast` for `mapIdx` preservation:**
Bypasses the k vs k+1 offset in `mapIdx` induction. Convert `Pairwise R l` to
`∀ i j, i < j → R (l.get i) (l.get j)` via `List.pairwise_iff_get`, use `simp` to
reduce `(l.mapIdx f).get i = f i (l.get i)`, then `Fin.cast` with `List.length_mapIdx`
bridges the Fin type mismatch. Proven in `mapIdx_preserves_pairwise_s`.

**`Nat.strongRecOn` with universally-quantified predicate:**
For induction over a custom measure (e.g., `p - k - 1`), state the predicate as
`∀ (d : ℕ) (k : Fin c.arity), measure(k) = d → goal(k)` — NOT just `goal(k)`.
This makes the IH useful for recursing on DIFFERENT positions.
```lean
have aux : ∀ (d : ℕ) (k : Fin c.arity), ... := by
  intro d; refine Nat.strongRecOn d ?_
  intro d' hd' k hik hkp hdeq
  -- hd' : ∀ m < d', ∀ k, ... → goal(k)
```

**`change` to expand `let m :=` bindings:**
When `unfold profileLT` creates `let m := min a.length b.length; ...`, use
`change (a ++ suffix).take (min (a ++ suffix).length b.length) < ...` to expand
the `let` into the full expression, enabling subsequent `rw`.

**`congrArg` for targeted list splitting:**
`congrArg (fun x => x.take n) (List.take_append_drop a.length b).symm` splits
`b.take n` into `(b.take a.length ++ b.drop a.length).take n` without rewriting
all occurrences of `b` in the goal.

**`List.Lex.append_both` for extending lex comparisons:**
If `a < b` (List.Lex) with `a.length = b.length`, then `a ++ s₁ < b ++ s₂`.
Used in `profileLT_append_left`.

**`Std.Asymm` for `List ℕ` lex order:**
`inferInstance : Std.Asymm (fun (x y : List ℕ) => x < y)`.
Use `inst.asymm b a h2 h1` (note: explicit args `b a`, then proofs).
Used in `profileLT_irrefl` and `profileLT_asymm`.

### Arithmetic cheat-sheet (since `omega` is linear-only)

| Identity | Lemma |
|---|---|
| `(a + b) * c = a*c + b*c` | `Nat.add_mul` |
| `1 * n = n` | `Nat.one_mul` |
| `(a * b) * c = a * (b * c)` | `Nat.mul_assoc` |
| `a * b = b * a` | `Nat.mul_comm` |
| `n^(m+1) = n^m * n` | `Nat.pow_succ` (NOT `n * n^m`) |
| `n ≤ m → n * k ≤ m * k` | `Nat.mul_le_mul_right k` (k is FIRST arg) |
| `a ≤ min b c` | `Nat.le_min.mpr ⟨hb, hc⟩` (iff, not function) |
| `take n l = l` | `(List.take_eq_self_iff l).mpr (n ≤ l.length)` |
| `take (n+1) (x :: l) = x :: take n l` | `rfl` (defeq, not a named lemma) |
| `m ≥ 1 → m = (m-1) + 1` | `Nat.sub_add_cancel hm_pos` |
| `(j : ℕ) = (i : ℕ) → j = i` (Fin) | `Fin.eq_of_val_eq` |
| `dif_pos`/`dif_neg` for `dite` | NOT `if_pos`/`if_neg` (those are for `ite`) |

---

## Key proven lemmas (all verified by clean build)

### Rank-tree geometry (sessions 6–7)
- `parent_right_of`: parent goes right (`i < parent(i)`)
- `parent_rank_lt`: parent has smaller rank
- `parent_interval`: all positions between `i` and `parent(i)` have rank ≥ rank i
- `parent_none_no_smaller`: root has rank ≤ all positions to its right
- `parent_in_interval`, `parent_interval_strict`, `parent_strict_rank`
- `rankProfile_root`, `rankProfile_nonempty`, `rankProfile_cons_parent`
- `rankProfile_elements_bound/strict_bound`, `rankProfile_suffix_bound/strict_bound`
- `rankProfile_prefix_of_interval`

### Profile ordering (sessions 8–11)
- `profileLT_irrefl`, `profileLT_asymm` (via `Std.Asymm`)
- `profileLT_append_left` (via `List.Lex.append_both` + `change`)
- `profileLT_append_last`, `profileLT_prefix_diverge`
- **`rp_idx`** — FULLY PROVEN (both directions, all 5 forward cases)
- **`rankProfile_extends`** — parent-tree reachability via strong induction
- `profileLT_rank` (lex encoding into natural numbers)
- `profile_stabilizes`, `soundness_conclusion`
- **`profileLEk_of_profileLT`** — k-cut monotonicity (session 11)
  - Helpers: `kcut_eq_self_of_all_lt`, `kcut_append_eq_of_boundary`,
    `kcut_append_extends_of_no_boundary`, `profileLT_strict_extend`,
    `kcut_cons_of_lt/ge`, `profileLT_cons_iff`, `lex_cons_heads`,
    `profileLEk_of_lex_aux`
  - Helpers (takeWhile/dropWhile): `takeWhile_all_eq`, `dropWhile_all_eq`,
    `isEmpty_true_iff_eq_nil`, `isEmpty_false_iff_ne_nil`, `bool_false_imp_ne_true`, `kp`
- **`profile_monotone`** — within-component position → profileLEk (session 11)

### Pipeline (sessions 3–5, 9–10)
- `reducedSucc_disjoint`, `reducedSucc_union_eq_image`, `reducedSucc_eq_leftChild_union_rightChild`
- `step_covers_reducedSucc`, `prune_preserves_union`
- `prune_keeps_nonempty`, `priority_even_iff_green`
- `preSliceToComponent_Q_t_eq` (bridge lemma)
- `run_containment` ✅ (no longer transitively sorried; will need a one-line rewire to `normalize'_preserves_union` in REFACTOR_PLAN R6)
- `mapIdx_preserves_pairwise_s` (via `pairwise_iff_get` + `Fin.cast`)
- `normalize_preserves_union`, `normalize_keeps_nonempty` — ⚠️ about the FLAT `normalize`; `normalize'` analogs needed (REFACTOR_PLAN R1).
- `preSliceToComponent_rank_eq_val`/`_parent_none`, `normalize_preserves_s_with_index`,
  `normalize_sorts_by_rank`, `sorted_nodup_pos_le_rank`, `step_ranks_nodup`,
  `step_rank_below_count`, `rightChild/leftChild_sorted_index_le*` — ⚠️ OBSOLETE
  flat-model hmono engine (marked in source); useless for tree-model hmono. See
  `REFACTOR_PLAN.md`.

---

## Bug history (for reference)

### `walkUp` fuel-guard bug (session 5, silent wrongness)
Guard was `if (p:ℕ) < (j:ℕ)` but `parent_right_of` gives `j < p`, so guard was
always FALSE — `rankProfile` silently returned `[c.rank i]` for all `i`.
Fixed to `if (j:ℕ) < (p:ℕ)`. No build error, just incorrect semantics.

### `prune` direction bug (session 3, hand-trace detected)
`pruneGo` absorbed empty-set ranks into the next non-empty to the RIGHT,
contradicting thesis det:402–404 ("onto the closest non-empty set to the LEFT").
Fixed by restructuring into `pruneWalk` (carries `held + trailing`).

### Phantom proofs incident (session 7)
8 "proven" lemmas from short-fast model were NEVER compiled. All had
hallucinated "✅ PROVED" markers. Mitigation: mandatory build-after-every-edit
rule (see `AGENTS.md`).

---

*Living document. Update per session. Keep only actionable knowledge.*