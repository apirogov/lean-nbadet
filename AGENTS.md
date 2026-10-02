# Lean NBA→DPA Determinization — Agent Rules

## MANDATORY: Build after EVERY .lean edit

After EVERY edit to a `.lean` file, you MUST run a build BEFORE doing anything else:

```bash
lake build 2>&1 | tee /tmp/build_check.log
```

(The ROOT target `LeanNbadet` imports every module.  Do NOT use the old
`…Correctness.Soundness` target: it does NOT import `Exec`, `Packaging`,
or `Completeness`, so those files could be broken while the check passes.)

Then check:
```bash
grep -c "^error:" /tmp/build_check.log
grep -c "declaration uses.*sorry" /tmp/build_check.log
```

If there are errors, FIX THEM before writing any new code. Do NOT write new
lemmas on top of broken foundations.

If you write a context note ("✅ PROVED", "DONE", etc.), you MUST have a
successful build (0 errors) in the most recent tool output. Marking something
as proven without a build is LYING.

## MANDATORY: One lemma at a time

Write ONE lemma → build → fix errors → build clean → THEN move to the next
lemma. Never write multiple lemmas without building.

## MANDATORY: Pipe build output to temp file

NEVER re-run `lake build` repeatedly to inspect errors. Builds take 2+ minutes.
Always pipe to `/tmp/build_check.log` and use `grep`/`read` to inspect.

## MANDATORY: NEVER run `lake clean`

NEVER run `lake clean` under any circumstances. It deletes 600+ cached mathlib
modules and wastes 30+ minutes of rebuild time. If a build hangs or fails:
- Kill the process (`pkill -9 lean`)
- Retry the build
- Do NOT clean the cache

Only a human may decide to run `lake clean` (e.g., for actual cache corruption).
