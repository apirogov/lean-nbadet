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
`9a6fbe02…` (mathlib `master` is on `v4.35.0-rc4`). Our pin is a 4-release
toolchain jump and ~196 cslib commits behind.

## Migration probe (2026-10-06): feasible, not yet adopted

The update was tried in a scratch clone (`/tmp/opencode/depcheck`, built at
Lean `v4.35.0-rc3` + cslib `e806c8e` + mathlib `9a6fbe02` with mathlib's
prebuilt cache).  Result: **the whole project builds green** after ~10 lines
of proof fixes; the cslib APIs used here (`setImage`, `mem_setImage`,
`setImage_empty`, `MTr`, `CanReach`, `NA.Buchi`) kept their names.  The fixes
were:

- `MergeTheory.lean` (6 sites): `rw [if_pos h]` / `rw [if_neg h]` →
  `simp only [h, if_true]` / `simp only [h, if_false]`; `rw [if_pos rfl]` →
  `simp only [Fin.val_mk, if_true]`.
- `Modular/Transition.lean`: `rwa [MComponent.toPreSlice_length,
  MComponent.step]` → `rw` + `simp only [MComponent.step,
  MComponent.ofComponent]` (structure `def`s no longer unfold through `rw`);
  `rw [MComponent.stepRank_left/right …]` → `congrArg Fin.val` + `rw` +
  `change` (the `(ofComponent c).arity` vs `c.arity` conversion is no longer
  visible at the simplifier's implicit transparency); `single_fin_eq_zero` →
  `have := i.isLt; simpa [ModularSetup.single] using this`.
- `Correctness/Soundness/ProfileMono.lean` (2 sites): the old
  `simp only [List.get_eq_getElem]` is rejected ("no progress"); since
  `List.get` and `getElem` are definitionally equal at default transparency,
  `unfold transSliceM; exact hrank` works.

Not free: the probe has **413 warnings** (deprecations: `if_pos` →
`ite_eq_left`, `if_neg` → `ite_eq_right`, `dif_pos` → `dite_eq_left`,
`Set.mem_setOf_eq` → `Set.mem_ofPred_eq`, plus module-system import hints).
Adopting the update would also need that deprecation cleanup to keep the
project's 0-warning standard.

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
