# LeanNbadet — contributor and agent rules

These rules apply to coding agents and other contributors.  User-facing
documentation belongs in `README.md`; this file is the workflow and quality
contract.

## Build after every Lean edit

After **every** edit to a `.lean` file, run a build before doing anything else:

```bash
lake build 2>&1 | tee /tmp/build_check.log
```

The default targets build both library roots, `LeanNbadet` and
`LeanNbadetExec`, and therefore import every library module.  Do not substitute
a narrow correctness target: it can miss broken executable, packaging, or
completeness modules.

Inspect the saved log rather than rerunning a build just to see errors:

```bash
grep -c "^error:" /tmp/build_check.log
grep -c "declaration uses.*sorry" /tmp/build_check.log
```

Fix all errors before adding more code.  Work in small increments:

1. Write one lemma or focused definition.
2. Build and inspect the log.
3. Fix errors and obtain a clean build.
4. Only then move to the next declaration.

Never claim that a declaration is proved, that the tree is green, or that a task
is done without a successful relevant build in the latest tool output.

## Never clean the build cache

Do not run `lake clean`.  It removes the cached mathlib modules and can cause a
very long rebuild.  If a build hangs or fails:

- stop the stuck Lean process;
- inspect the saved log;
- retry without deleting the cache.

Only a human may authorize `lake clean` for actual cache corruption.

## Required quality gate

Run this before every commit:

```bash
scripts/check-quality.sh
```

The required result is:

- **0 errors, 0 warnings, and 0 sorries** under
  `weak.linter.mathlibStandardSet = true`;
- no findings from `lake exe runLinter LeanNbadet LeanNbadetExec`;
- no findings from `lake exe lint-style LeanNbadet LeanNbadetExec`;
- successful root checks with `lake exe mk_all --check --lib LeanNbadet` and
  `lake exe mk_all --check --lib LeanNbadetExec`;
- successful transitive `Cslib.Init` check via
  `scripts/check-init-imports.py`;
- no unused imports reported by
  `lake shake --keep-public --keep-implied --keep-prefix LeanNbadet LeanNbadetExec`;
- no forbidden code bypasses reported by `scripts/check-workarounds.py`
  (comment/string-aware scan with a synthetic self-test);
- only `propext`, `Classical.choice`, and `Quot.sound` (or a subset) reported
  by `scripts/check-axioms.py` for the main capstones;
- successful `lake build` and `lake test`.

`scripts/install-hooks.sh` installs the tracked pre-commit hook for Lean changes.
Do not disable linters, add `allowNonModules`, or add `@[nolint]`/local options;
the workaround audit enforces this mechanically.  Write explanations of banned
constructs in comments or docstrings, where the scanner ignores prose.  The
existing reviewed `attribute [local instance] Classical.propDecidable`
declarations, ordinary `noncomputable` definitions, and legitimate `set_option`
commands remain allowed.

## Lean style

Follow the existing module conventions:

- start library files with the copyright header and `module`;
- use `public import` and `@[expose] public section`;
- keep lines to at most 100 characters;
- use camelCase declaration names;
- add docstrings to public declarations;
- keep test-only non-`module` `#eval` leaves inside `LeanNbadetTests`.

The existing `LeanNbadetTests` `allowNonModules` exception is deliberate.  It is
not permission to add similar exceptions to the shipped libraries.

## Soundness and architecture guardrails

- No `sorry`, custom project axioms, `native_decide`, `partial`/`unsafe` shortcuts
  in certified code, heartbeat overrides, or linter suppressions.  The
  quality-gate workaround audit rejects these mechanically; the axiom audit
  separately verifies that the main capstones use only Lean's three standard
  axioms.
- Do not add a parallel base, modular, or executable language-correctness proof.
  Base correctness uses the one-tuple modular specialization; executable
  correctness uses refinement and priority-sequence correspondence.
- The deterministic-SCC and accepting-breakpoint rules have different
  correctness obligations.  Do not force them into a single proof interface.
- Use the ranked `sccSetup`/`extSetup`.  The literal unranked rejecting buffer
  is unsound in this model; `LeanNbadetTests/ZeroRedBufferRegression.lean`
  contains the counterexample.  Do not substitute it for the ranked setup.
- A semantic change needs an appropriate proof obligation and regression check.
  Preserve the public capstones indexed in `THESIS_MAP.md` unless a deliberate
  API migration is explicitly requested.
- Concrete materialization must not silently truncate output.  Keep fueled
  exploration structurally recursive and return explicit fuel exhaustion.

## Dependencies and caches

`lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` are the authoritative
dependency records.  `README.md` only summarizes their current pins.

For a dependency update:

1. Work in a scratch clone, worktree, or isolated branch and record the previous
   toolchain/CSLib/mathlib revisions in the commit message.
2. Update the toolchain and CSLib revision together as required by the target
   dependency graph.
3. Use `lake update` and, where appropriate, `lake exe cache get` to obtain
   dependencies and prebuilt mathlib artifacts.
4. Run the full quality gate and resolve every warning before adopting the
   update.
5. Update the dependency summary in `README.md`.

Do not delete `.lake` to make an update work.

## Documentation ownership

Keep each document focused on its purpose:

- `README.md`: current capabilities, interface selection, a small usage example,
  build/test instructions, and current dependency summary.
- `THESIS_MAP.md`: the current thesis-to-module/theorem correspondence and the
  register of deviations and implementation choices.  Do not narrate retired
  proofs, migrations, or how the architecture evolved.
- `PLAN.md`: remaining work and standing constraints on future changes.  Remove
  completed work packages instead of accumulating implementation history.
- `AGENTS.md`: contributor workflow, quality gates, architecture guardrails,
  dependency updates, and documentation ownership.

Update affected documentation in the same change as the code.  Do not copy large
API inventories or historical status reports between these files.
