---
description: Build, check for errors, and report. Must be run after every .lean edit.
agent: build
---

Run `lake build LeanNbadet.Determinize.Correctness.Soundness 2>&1 | tee /tmp/build_check.log`.

Then:
1. Count errors: `grep -c "^error:" /tmp/build_check.log`
2. Count sorries: `grep -c "declaration uses.*sorry" /tmp/build_check.log`
3. If there are ANY errors, list them with file:line and the error message.
4. If the build succeeded, state: "BUILD CLEAN: 0 errors, N sorries" with the sorry list.

This command MUST be run after every edit to a .lean file. No exceptions.
