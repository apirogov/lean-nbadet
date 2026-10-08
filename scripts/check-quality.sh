#!/usr/bin/env bash
# Pinned quality gate for LeanNbadet (see AGENTS.md).
# Requires: 0 errors, 0 warnings (strict CSLib lints are enabled in
# lakefile.toml), 0 sorries, and `runLinter` clean.
set -euo pipefail
cd "$(dirname "$0")/.."
LOG=$(mktemp)
trap 'rm -f "$LOG"' EXIT
lake build > "$LOG" 2>&1 || { cat "$LOG"; echo "QUALITY FAIL: build errors" >&2; exit 1; }
lake build LeanNbadetTests >> "$LOG" 2>&1 || { cat "$LOG"; echo "QUALITY FAIL: test-driver build errors" >&2; exit 1; }
errs=$(grep -c '^error:' "$LOG" || true)
warns=$(grep -c '^warning:' "$LOG" || true)
sorries=$(grep -c 'declaration uses.*sorry' "$LOG" || true)
if [ "$errs" -ne 0 ] || [ "$warns" -ne 0 ] || [ "$sorries" -ne 0 ]; then
  grep -E '^error:|^warning:' "$LOG" | head -40
  echo "QUALITY FAIL: errors=$errs warnings=$warns sorries=$sorries" >&2
  exit 1
fi
if ! lake exe runLinter LeanNbadet; then
  echo "QUALITY FAIL: runLinter findings" >&2
  exit 1
fi
echo "QUALITY OK: 0 errors, 0 warnings, 0 sorries, runLinter clean"
