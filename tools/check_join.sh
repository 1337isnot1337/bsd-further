#!/usr/bin/env bash
# Compare the original and reduced RADCOM Join proof terms with Lean 4.34.1.
# Run from the reduced project root in the Lean environment after building imports.
# Pass the original lean source directory. --wiring checks only abstract signatures.
set -euo pipefail
src=${1:?pass the original lean source directory}
join=OAI/NumberTheory/BSD/RADCOM/Join
new=$join/Part24.lean
work=$(mktemp -d "${TMPDIR:-.}/join-check-XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$(realpath "$work"):${LEAN_PATH:-}"
args=(-j1 -DautoImplicit=false -Dbackward.isDefEq.respectTransparency=false
      -Dbackward.inferInstanceAs.wrap.reuseSubInstances=false)
# The new endpoint consumes LowerShort. Omit the wrappers for the previous endpoint.
awk '/^public theorem/ {skip=($3 ~ /[.]Join[.](EllipticRank[.]Upper|Lower|MainStatement)$/)}
  !skip && !/^((public )?import|module)/' "$src"/"$join"/Part*.lean > "$work/upstream"
# The scalar estimate now receives the rational zero bound directly.
echo "Comparing the expanded wiring with the scalar input changed to Zeta.RH ℚ."
sed 's/RADCOM[.]pnt_effective$/RADCOM.rational_line/;
     s/@_root_[.]OAI[.]NumberTheory[.]RankCircuits[.]PNT[.]Effective :=$/@_root_.OAI.NumberTheory.RankCircuits.Zeta.RH ℚ :=/' \
  "$work/upstream" > "$work/original"
case "${2:-}" in
  --wiring)
    echo "Abstract wiring only. No upstream mathematical proofs checked."
    sed -i 's/RankCircuits[.]Zeta[.]RH ℚ/RankCircuits.RationalLine/g' "$work/original"
    awk -f tools/join_signatures.awk "$work/original" > "$work/Signatures.lean"
    lean "${args[@]}" -R "$work" -o "$work/Signatures.olean" "$work/Signatures.lean"
    printf 'module\npublic import Signatures\nimport Mathlib\n' > "$work/Compare.lean"
    ;;
  '')
    sed '/^\/-!/,$d' "$new" > "$work/Compare.lean"
    ;;
  *) echo 'unknown option' >&2; exit 2 ;;
esac
{
  echo 'import Lean'
  sed 's/^public theorem/theorem/;s/OAI.NumberTheory.BSD.RADCOM.Join\./OAI.NumberTheory.BSD.RADCOM.OldJoin./g' "$work/original"
  sed -n '/^\/-!/,$p' "$new"
  n=$(grep -Ec '^(public )?theorem ' "$new")
  sed "s/NUMBER_REDUCED/$n/" tools/join_compare.lean.in
} >> "$work/Compare.lean"
lean "${args[@]}" -R "$work" "$work/Compare.lean"
