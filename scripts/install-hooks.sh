#!/usr/bin/env bash
# Install the tracked pre-commit quality gate into this checkout.
set -euo pipefail

ROOT=$(git rev-parse --show-toplevel)
install -m 755 "$ROOT/scripts/pre-commit" "$ROOT/.git/hooks/pre-commit"
