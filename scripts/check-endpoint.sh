#!/usr/bin/env bash
# Check the final deduction with exactly three results as explicit hypotheses.
set -euo pipefail
cd "$(dirname "$0")/.."

emit() {
  sed '
    /^import .*\.Join\.Part24$/d
    /^import .*\.EllipticRank\.Main$/d
    /^import .*\.LT\.Coda$/cimport OAI.NumberTheory.RankCircuits.XL.Modularity
    s/^theorem weakBSD :/private theorem weakBSD_of_inputs (modularity : RankCircuits.XL.Modularity)\n    (arithmetic : RankCircuits.Arithmetic) (lower : BSD.RADCOM.LowerShort) :/
    s/RankCircuits.LT.modularity E/modularity E/
    s/EllipticRank.arithmetic E/arithmetic E/
    s/BSD.RADCOM.Join.LowerShort E/lower E/
  ' OAI/NumberTheory/BSD/WeakBSD.lean
  echo '#print axioms WeierstrassCurve.Affine.Rat.weakBSD_of_inputs'
}

if [[ ${1:-} == --emit ]]; then
  emit
  exit
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
emit > "$work/Endpoint.lean"
mapfile -t imports < <(awk '$1=="import" || ($1=="public" && $2=="import"){print $NF}' "$work/Endpoint.lean")
lake build "${imports[@]}"
lake env lean -DautoImplicit=false "$work/Endpoint.lean" | tee "$work/check.log"
tr -s '[:space:]' ' ' < "$work/check.log" | grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' >/dev/null
