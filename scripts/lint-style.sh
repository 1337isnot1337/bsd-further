#!/usr/bin/env bash
# Run Mathlib's text-based style linters (`lake exe lint-style`) on every tracked OAI module.
# Pass --fix to apply the automatic fixes. Exceptions are listed in scripts/nolints-style.txt.
set -euo pipefail
cd "$(dirname "$0")/.."

# lint-style checks the imports of the module it is given, so a temporary root imports them all.
if [[ -e OAI.lean ]]; then
  echo 'OAI.lean already exists; remove it first.' >&2
  exit 1
fi
trap 'rm -f OAI.lean' EXIT
git -c core.quotePath=false ls-files -- 'OAI/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' -e 's/^/import /' > OAI.lean

# Building lint-style needs only about 150 Mathlib modules, so skip the full cache download.
MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe lint-style "$@" OAI
