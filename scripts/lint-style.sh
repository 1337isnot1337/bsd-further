#!/usr/bin/env bash
# Run Mathlib's text-based style linters (`lake exe lint-style`) on every tracked OAI module.
# Pass --fix to apply the automatic fixes. Exceptions are listed in scripts/nolints-style.txt.
set -euo pipefail
cd "$(dirname "$0")/.."

# Mathlib checks only direct imports in the root's own top-level namespace.
# Keep the root inside OAI and give each invocation its own file.
root=$(mktemp OAI/StyleLintXXXXXXXX.lean)
trap 'rm -f -- "$root"' EXIT
git -c core.quotePath=false ls-files -- 'OAI/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' -e 's/^/import /' > "$root"

# Building lint-style needs only about 150 Mathlib modules, so skip the full cache download.
module=${root%.lean}
MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe lint-style "$@" "${module//\//.}"
