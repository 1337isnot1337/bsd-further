#!/usr/bin/env bash
# Parse local imports and report the source size without downloading Mathlib.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Native code keeps the byte count fast across the whole proof.
lean -c "$work/closure.c" checks/Closure.lean
leanc -O2 -o "$work/closure" "$work/closure.c"

if [[ $# == 1 ]]; then
  base=$(git rev-parse --verify --end-of-options "$1^{commit}")
  git diff --exit-code "$base" HEAD -- ComparatorChallenges
  mkdir "$work/base"
  git archive "$base" -- OAI | tar -x -C "$work/base"
  echo "Base commit $base"
  "$work/closure" "$work/base"
fi

echo "Current proof"
"$work/closure" . --list > "$work/reached"
git -c core.quotePath=false ls-files -- 'OAI/*.lean' | sort > "$work/tracked"
sort -o "$work/reached" "$work/reached"
if ! diff -u --label 'tracked sources' --label 'reachable sources' "$work/tracked" "$work/reached"; then
  echo 'Check for unused modules (-) or new files that still need git add (+).' >&2
  exit 1
fi
echo "All tracked project modules are reachable. Proof terms were not checked."
