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
**D5:** Root invariant `α(n)=1` as proof-field; `normalize` proves it each step.
**D6:** Pairwise-distinct fresh ranks for `step` left children (proof variant, not literal `n+1`).
**D7:** `merge = identity` (Muller–Schupp canonical); choice-independence theorem later.
**D8:** Executable core (`step`/`prune`/`normalize` are real `def`s for `#eval` auditability).
**D9:** König's lemma from Mathlib (`konig_finite` ✅ proved, reusable).
**D10:** cslib read-only — missing notions defined in `LeanNbadet`.
**D12:** Gentle pedagogy — Lean explained in Haskell terms.

**Risk #14:** relocate-rank-profile lemma (opt:299-302) — asserted in thesis, not proved. Required proof task for Phase 7.

---

## Sorry tracker (3 + 1 in Examples, as of session 10)

| # | Location | What | Status |
|---|---|---|---|
| 1 | Pipeline:921 | `msComponentTransition` hdj — `hmg_pair`: step+prune pairwise disjointness | Normalize preservation proven; step+prune chain needs `Pairwise_flatMap` for `List.range` + sublist lemma |
| 2 | Soundness:1540 | `profile_monotone` — statement incomplete | Missing pipeline connection hypotheses between c and c' |
| 3 | Soundness:1762 | `run_containment` — transitive from #1 | Will close when #1 closes |
| 4 | Examples:159 | `thesisPruned_eq_expected` — noncomputable `prune` | `Classical.propDecidable` blocks `decide`/`native_decide` |

`soundness` steps 3+4: `by trivial` (theorem type is `True` placeholder).
`rp_idx`: FULLY PROVEN ✅ (both directions, all 5 forward cases).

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

### Profile ordering (sessions 8–10)
- `profileLT_irrefl`, `profileLT_asymm` (via `Std.Asymm`)
- `profileLT_append_left` (via `List.Lex.append_both` + `change`)
- `profileLT_append_last`, `profileLT_prefix_diverge`
- **`rp_idx`** — FULLY PROVEN (both directions, all 5 forward cases)
- **`rankProfile_extends`** — parent-tree reachability via strong induction
- `profileLT_rank` (lex encoding into natural numbers)
- `profile_stabilizes`, `soundness_conclusion`

### Pipeline (sessions 3–5, 9–10)
- `reducedSucc_disjoint`, `reducedSucc_union_eq_image`, `reducedSucc_eq_leftChild_union_rightChild`
- `step_covers_reducedSucc`, `normalize_preserves_union`, `prune_preserves_union`
- `prune_keeps_nonempty`, `priority_even_iff_green`
- `preSliceToComponent_Q_t_eq` (bridge lemma)
- `run_containment` (uses `msComponentTransition` — transitive sorry)
- `mapIdx_preserves_pairwise_s` (via `pairwise_iff_get` + `Fin.cast`)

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