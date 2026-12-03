# Dependency pins, update policy, and revert procedure

The build is pinned; the exact versions are tracked in git:

| Dependency | Pin | Where |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.35.0-rc3` | `lean-toolchain` |
| cslib (direct) | `leanprover/cslib` @ `e806c8e639ed114bae022841ee2a3e92c0082dbe` (2026-10-06) | `lakefile.toml`, `lake-manifest.json` |
| mathlib (via cslib) | `leanprover-community/mathlib4` @ `9a6fbe02d04cd1f582eac50a8a4e34ad67582169` | `lake-manifest.json` |
| other transitive deps | aesop/batteries/… | `lake-manifest.json` |

**Status (2026-10-07): migrated and green.**  The migration from
(Lean `v4.31.0-rc2`, cslib `87c249d`, mathlib `73b2611`) to the pins above
(– a 4-release toolchain jump and ~196 cslib commits) was validated in a
scratch clone first and then adopted here, including **full adoption of the
module system**.  Full build: 1838 jobs, 0 errors, 0 warnings.

## What the migration changed

- Deprecation renames across 39 files: `if_pos` → `ite_eq_left`, `if_neg` →
  `ite_eq_right`, `if_true` → `ite_true`, `if_false` → `ite_false`,
  `dif_pos` → `dite_eq_left`, `dif_neg` → `dite_eq_right`,
  `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`.
- Three small proof fixes (semantics-preserving):
  `MergeTheory` (`if`-simp sites), `Modular/Transition` (structure `def`s
  no longer unfold through `rw`; `stepRank` proof-argument visibility),
  `Correctness/Soundness/ProfileMono` (`List.get`/`getElem` are definitionally
  equal at default transparency, so `exact` suffices).
- Style: `haveI` → `have` (3 sites), two unused `simp` arguments removed.
- **Module system: adopted.**  All library files are `module` files using
  `public import` (preserves the old transitive-import behavior) and
  `@[expose] public section` (preserves definitional unfolding across
  modules).  The library declares `globs = ["LeanNbadet", "LeanNbadet.+"]`,
  and the generated root `LeanNbadet.lean` imports every module (checked by
  `lake exe mk_all --check`).  The executable demos live in the separate
  `LeanNbadetTests` library (`LeanNbadetTests/ExecDemo.lean` and
  `ModularDemo.lean`).  That library sets `allowNonModules = true` because
  those demos are deliberately non-`module` leaves: a `module` file cannot
  import a non-`module` file, and the classic interpreter keeps `#eval`
  working without native precompilation (`precompileImports` would otherwise
  be needed, at the cost of a one-time native build of mathlib).

## Reverting

The git tag `deps-pin-4.31.0-rc2-cslib-87c249d` marks the last pre-migration
commit.  To revert:

```bash
git checkout deps-pin-4.31.0-rc2-cslib-87c249d -- \
    lean-toolchain lakefile.toml lake-manifest.json
lake build      # refetches packages; do NOT run `lake clean`
```

(A local archive of the pre-migration `.lake` was kept as `.lake.old-4.31`
at migration time; it is git-ignored and can be deleted.)

## Future updates

1. Record the revert point (commit + tag/SHA of `lean-toolchain`,
   `lakefile.toml`, `lake-manifest.json`).
2. Work in a scratch clone or a branch: bump `lean-toolchain` to the
   toolchain required by the target mathlib (see cslib's `lean-toolchain`),
   update the cslib `rev`, `lake update`, `lake exe cache get` (prebuilt
   mathlib), then `lake build` and clean warnings.
3. Adopt only after a 0-error/0-warning build.  Never run `lake clean`
   (600+ cached mathlib modules, 30+ minutes lost).
