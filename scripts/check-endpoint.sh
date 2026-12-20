#!/usr/bin/env bash
# Check the last implication in isolation. The three large input results become
# explicit parameters. No placeholder proofs or axioms are added.
set -euo pipefail
cd "$(dirname "$0")/.."
base=OAI/NumberTheory
rc=$base/RankCircuits
target=$base/BSD/WeakBSD.lean

emit() {
  # Keep all small imports. Isolate the short-model construction from HW.Model
  # by taking its exact equations and proof, omitting the theta-function setup.
  sed -n '/^module$/,/^namespace OAI.NumberTheory.BSD$/{
    /^namespace /d
    /import .*\.Join\.Part24$/d
    /import .*\.EllipticRank\.Main$/d
    /import .*\.LT\.Coda$/cimport OAI.NumberTheory.RankCircuits.XL.Modularity
    /import .*Analytic.HW.Model$/cimport OAI.NumberTheory.RankCircuits.Analytic.HW.Reduction
    p
  }' "$target"
  echo 'namespace OAI.NumberTheory.RankCircuits.EC'
  sed -n '/^def shortCurve /p; /^def Admissible /,+1p' "$rc/EC/Atlas.lean"
  echo 'end OAI.NumberTheory.RankCircuits.EC'
  sed -n '/^namespace OAI.NumberTheory.RankCircuits.HW$/,/^lemma eventually_large/{
    /attribute \[local instance\]/d
    /^lemma eventually_large/d
    p
  }' "$rc/Analytic/HW/Model.lean"
  echo 'end OAI.NumberTheory.RankCircuits.HW'

  sed -n '/^namespace OAI.NumberTheory.BSD$/,$p' "$target" | sed '
    s/^theorem weakBSD :/private theorem weakBSD_of_inputs (modularity : RankCircuits.XL.Modularity)\n    (arithmetic : RankCircuits.Arithmetic) (lower : BSD.RADCOM.LowerShort) :/
    s/RankCircuits.LT.modularity E/modularity E/
    s/EllipticRank.arithmetic E/arithmetic E/
    s/BSD.RADCOM.Join.LowerShort E/lower E/
  '
  echo '#print axioms WeierstrassCurve.Affine.Rat.weakBSD_of_inputs'
}

if [[ ${1:-} == --emit ]]; then
  emit
  exit
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
emit > "$work/Endpoint.lean"
mapfile -t imports < <(awk '$1=="import"{print $2} $1=="public" && $2=="import"{print $3}' "$work/Endpoint.lean")
lake build "${imports[@]}"
lake env lean -DautoImplicit=false "$work/Endpoint.lean" | tee "$work/check.log"
tr -s '[:space:]' ' ' < "$work/check.log" | grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' >/dev/null
