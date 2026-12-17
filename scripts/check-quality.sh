#!/usr/bin/env bash
# Pinned quality gate for LeanNbadet (see AGENTS.md).
# Requires: 0 errors, 0 warnings (strict CSLib lints are enabled in
# lakefile.toml), 0 sorries, and `runLinter` clean.
set -euo pipefail
cd "$(dirname "$0")/.."
LOG=$(mktemp)
trap 'rm -f "$LOG"' EXIT
if ! python3 scripts/check-workarounds.py; then
  echo "QUALITY FAIL: workaround audit findings" >&2
  exit 1
fi
lake build --wfail --iofail > "$LOG" 2>&1 || { cat "$LOG"; echo "QUALITY FAIL: build errors" >&2; exit 1; }
lake test >> "$LOG" 2>&1 || { cat "$LOG"; echo "QUALITY FAIL: test-driver build/run errors" >&2; exit 1; }
errs=$(grep -c '^error:' "$LOG" || true)
warns=$(grep -c '^warning:' "$LOG" || true)
sorries=$(grep -c 'declaration uses.*sorry' "$LOG" || true)
if [ "$errs" -ne 0 ] || [ "$warns" -ne 0 ] || [ "$sorries" -ne 0 ]; then
  grep -E '^error:|^warning:' "$LOG" | head -40
  echo "QUALITY FAIL: errors=$errs warnings=$warns sorries=$sorries" >&2
  exit 1
fi
if ! lake exe runLinter LeanNbadet LeanNbadetExec; then
  echo "QUALITY FAIL: runLinter findings" >&2
  exit 1
fi
if ! lake exe lint-style LeanNbadet LeanNbadetExec; then
  echo "QUALITY FAIL: text-style findings" >&2
  exit 1
fi
if ! lake exe mk_all --check --lib LeanNbadet; then
  echo "QUALITY FAIL: root import aggregator is stale" >&2
  exit 1
fi
if ! lake exe mk_all --check --lib LeanNbadetExec; then
  echo "QUALITY FAIL: executable companion aggregator is stale" >&2
  exit 1
fi
if ! python3 scripts/check-init-imports.py; then
  echo "QUALITY FAIL: modules missing transitive Cslib.Init import" >&2
  exit 1
fi
if ! lake shake --keep-public --keep-implied --keep-prefix LeanNbadet LeanNbadetExec; then
  echo "QUALITY FAIL: unused imports" >&2
  exit 1
fi
if ! python3 scripts/check-axioms.py; then
  echo "QUALITY FAIL: capstone axiom audit findings" >&2
  exit 1
fi
echo "QUALITY OK: workaround audit, build, tests, runLinter, text style, root imports, init imports, minimized imports, axiom audit"
