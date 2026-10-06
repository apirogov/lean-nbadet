# Dependency pins, update policy, and revert procedure

The build is pinned; the exact versions are tracked in git:

| Dependency | Pin | Where |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.31.0-rc2` | `lean-toolchain` |
| cslib (direct) | `leanprover/cslib` @ `87c249dac6d87c09469e9655be6cb737d58ca1d0` (2026-06-13) | `lakefile.toml`, `lake-manifest.json` |
| mathlib (via cslib) | `leanprover-community/mathlib4` @ `73b2611ac34fe053446b21322ee51d19cb27b3e7` (2026-06-10) | `lake-manifest.json` |
| other transitive deps | aesop/batteries/… | `lake-manifest.json` |

Current status: **not migrated** to cslib `main`. As of 2026-10-06, cslib
`main` is `e806c8e…` and requires `leanprover/lean4:v4.35.0-rc3` with mathlib
`9a6fbe02…` (mathlib `master` is on `v4.35.0-rc4`). Our pin is therefore a
4-release toolchain jump and ~196 cslib commits behind, with API churn in the
`LTS`/`NA` modules this project builds on.  Updating is a migration project,
not a routine bump; do it only when a needed feature or bugfix requires it.

## Safe update procedure

1. Record the revert point: the current pins are in the committed
   `lean-toolchain` / `lakefile.toml` / `lake-manifest.json` (and there is a
   git tag `deps-pin-4.31.0-rc2-cslib-87c249d`).
2. Work in a **scratch clone or a branch**, never in-place:
   - bump `lean-toolchain` to the toolchain required by the target mathlib
     (see cslib's `lean-toolchain`);
   - update the cslib `rev` in `lakefile.toml` (or use `main`);
   - `lake update`, `lake exe cache get` (prebuilt mathlib), then `lake build`.
3. If the migration is not cheap, revert with

   ```bash
   git checkout deps-pin-4.31.0-rc2-cslib-87c249d -- \
       lean-toolchain lakefile.toml lake-manifest.json
   lake build
   ```

   Never run `lake clean` (600+ cached mathlib modules, 30+ minutes lost).
