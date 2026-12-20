#!/usr/bin/env bash
# Compare the original and reduced RADCOM Join proof terms with Lean 4.34.1.
# Run from the reduced project root in the Lean environment after building imports.
# Pass the original lean source directory. --wiring checks only abstract signatures.
set -euo pipefail
src=${1:?pass the original lean source directory}
join=OAI/NumberTheory/BSD/RADCOM/Join
new=$join/Part24.lean
# Inline the common board and table argument in the new proof terms.
service=OAI/NumberTheory/BSD/RADCOM/C02/TPM/Service.lean
work=$(mktemp -d "${TMPDIR:-.}/join-check-XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$(realpath "$work"):${LEAN_PATH:-}"
args=(-j1 -DautoImplicit=false -Dbackward.isDefEq.respectTransparency=false
      -Dbackward.inferInstanceAs.wrap.reuseSubInstances=false)
# The endpoint now supplies both prime estimates from its own modular atlas.
awk '/^public theorem/ {skip=($3 ~ /[.]Join[.](EllipticRank[.]Upper|Lower|MainStatement|RankCircuits[.]XL[.]Modularity|ST[.]RankinService|C09[.]Energy[.]AnalyticInput)$/)}
  !skip && !/^((public )?import|module)/' "$src"/"$join"/Part*.lean > "$work/upstream"
# The scalar estimate now receives the rational zero bound directly.
echo "Comparing expanded wiring through LowerShort, excluding the old Upper, Lower and MainStatement."
echo "The scalar input changes from PNT.Effective to Zeta.RH ℚ. Arithmetic now receives HaarTraces from C07."
echo "The endpoint supplies the local polynomials to Arithmetic and both prime estimates to LowerShort."
echo "The new Haar proof has no upstream counterpart. Its eight arguments are compared."
echo "The old modularity, Rankin and analytic providers are excluded. C09 gets the rational zero bound directly."
echo "Split.theory now takes the four original external inputs to the splitting construction."
echo "Capacity lemmas are applied directly. The old RegionTheory argument is omitted."
echo "Binary matching now uses CodeFacts directly in C11.opStepTheorem and C11.XY.unaryService."
echo "Abelization and extension up to isomorphism use the concrete theorems."
echo "Cone estimates use the stair and fee comparison lemmas directly."
echo "The C10 platen and C11 grid proofs now apply spectator stability and installation directly."
echo "Pencil families use rank and degree lemmas directly. The mixed extension uses Pen.Laws."
echo "Cohomology uses base change and product theorems directly."
echo "Chart transport, scores and energy use their concrete proofs."
echo "Emitter lemmas are applied directly. The comparison omits the IntegralAPI provider."
echo "Aliases and TPM.supply are expanded. The comparison excludes provider internals."
sed 's/RADCOM[.]pnt_effective$/RADCOM.rational_line/;
     s/@_root_[.]OAI[.]NumberTheory[.]RankCircuits[.]PNT[.]Effective :=$/@_root_.OAI.NumberTheory.RankCircuits.Zeta.RH ℚ :=/' \
  "$work/upstream" |
# Drop the old Rankin input, specialize the analytic input and make the Haar argument explicit.
awk '
  BEGIN { r="OAI.NumberTheory.BSD.RADCOM."; j=r "Join." }
  # The nine intermediate Split tasks are ordinary theorems now. Retain
  # their external dependencies in first-use order, including VenueTask.
  /^public theorem / {
    capacity=($3 ~ /[.]Join[.]HMat[.]RegionTheory$/)
    regions+=capacity
    emission=($3 ~ /[.]Join[.]HW[.]Ent[.]IntegralAPI$/)
    emitters+=emission
    scores=($3 ~ /[.]Join[.]Label[.]Scored[.](Chart|Energy)?API$/)
    scored+=scores
    higher=($3 ~ /[.]Join[.]AG[.]Cohigher$/)
    highers+=higher
    mixed=($3 ~ /[.]Join[.]Renew[.]MixedTheory[.]/)
    family=($3 ~ /[.]Join[.]Pen[.]FamilyService$/)
    families+=family
    install=($3 ~ /[.]Join[.](C10[.]SpectatorService|C11[.]WordGrid[.]InstallService)$/)
    installs+=install
    fee=($3 ~ /[.]Join[.]Coh[.]FeeTheory$/)
    fees+=fee
    abel=($3 ~ /[.]Join[.]Sheet[.]Abel(UpTo)?Theory$/)
    categories+=abel
    binary=($3 ~ /[.]Join[.]C11[.]GrAssign[.]BinaryService$/)
    binaries+=binary
    opstep=($3 ~ /[.]Join[.]C11[.]OpStepTheorem$/)
    task=($3 ~ /[.]Join[.]Split[.](Upgrade|Fitting|Lift|Read|Install|Correct|Execute|Amplify|Reduce)Task[. ]?/)
    if (task) { internal[$3]=1; tasks++ }
    combine=($3 ~ /[.]Join[.]Split[.]Theory[.]/)
  }
  abel { next }
  /[.]Join[.]Sheet[.]AbelTheory[)]$/ { abelargs++; next }
  /[.]Join[.]Sheet[.]AbelUpToTheory[)]$/ { isoargs++; next }
  fee { next }
  /[.]Join[.]Coh[.]FeeTheory[)]$/ { feeargs++; next }
  install { next }
  /[.]Join[.]C10[.]SpectatorService[)]$/ { specargs++; next }
  /[.]Join[.]C11[.]WordGrid[.]InstallService[)]$/ { gridargs++; next }
  family { next }
  /[.]Join[.]Pen[.]FamilyService[)]$/ {
    if (mixed) { sub(/Pen[.]FamilyService/, "Pen.Laws"); print; mixedlaws++ }
    familyargs++; next
  }
  higher { next }
  /[.]Join[.]AG[.]Cohigher[)]$/ { higherargs++; next }
  scores { next }
  /[.]Join[.]Label[.]Scored[.]API[)]$/ { scoreargs++; next }
  /[.]Join[.]Label[.]Scored[.]ChartAPI[)]$/ { chartargs++; next }
  /[.]Join[.]Label[.]Scored[.]EnergyAPI[)]$/ { energyargs++; next }
  emission { next }
  /[.]Join[.]HW[.]Ent[.]IntegralAPI[)]$/ { emargs++; next }
  binary { next }
  /[.]Join[.]C11[.]GrAssign[.]BinaryService[)]$/ { bsargs++; next }
  opstep && /[.]Join[.]C11EC[.]PathFacts[)]$/ {
    print "      (@_root_." j "C11EC.CodeFacts)"
    codes++
  }
  capacity { next }
  /[.]Join[.]HMat[.]RegionTheory[)]$/ { capargs++; next }
  task && /^      [(]@.*[)]$/ {
    dep=$1; sub(/^[(]@_root_[.]/,"",dep); sub(/[)]$/,"",dep)
    if (!(dep in internal) && !seenArg[dep]++) args[++argc]=$0
  }
  task { next }
  combine && /^      [(]@.*[)]$/ {
    if (!narg++) for (i=1; i<=argc; ++i) print args[i]
    next
  }
  /[.]Join[.]ST[.]RankinService[)]$/ { seen++; next }
  /[.]Join[.]C09[.]Energy[.]AnalyticInput[)]$/ {
    sub(/Join[.]C09[.]Energy[.]AnalyticInput/, "Join.RankCircuits.PNT.Effective"); moved++
  }
  /^public theorem .*Join[.]RankCircuits[.]Arithmetic :$/ {
    print "public theorem " j "HaarInput :"
    print "    @_root_.OAI.NumberTheory.RankCircuits.HW.HaarTraces :="
    print "  @_root_." r "haarTraces"
    split("EvalTheory Tower.Existence C04.Construction C06.Stage C07.Stage C08.PhasePriceTheory C08.PriceTheory PhaseRF.CollisionThm", inputs, " ")
    for (i=1; i<=8; ++i) print "      (@_root_." j inputs[i] ")"
    print ""
    n++
  }
  { sub(/Join[.]RankCircuits[.]Arithmetic/, "Join.arithmetic"); print }
  /^  @_root_[.]OAI[.]NumberTheory[.]EllipticRank[.]arithmetic$/ {
    print "      (@_root_." j "HaarInput)"
    m++
  }
  END { if (n!=1 || m!=1 || seen!=1 || moved!=1 || tasks!=9 || argc!=4 || narg!=6 || regions!=1 || capargs!=25 || binaries!=1 || bsargs!=2 || codes!=1 || emitters!=1 || emargs!=5 || scored!=3 || scoreargs!=7 || chartargs!=5 || energyargs!=1 || highers!=1 || higherargs!=7 || families!=1 || familyargs!=7 || mixedlaws!=1 || installs!=2 || specargs!=1 || gridargs!=1 || fees!=1 || feeargs!=1 || categories!=2 || abelargs!=4 || isoargs!=1) exit 1 }
' > "$work/original"
case "${2:-}" in
  --wiring)
    echo "Abstract wiring only. No upstream mathematical proofs checked."
    sed -i 's/RankCircuits[.]Zeta[.]RH ℚ/RankCircuits.RationalLine/g' "$work/original"
    awk -f tools/join_signatures.awk "$work/original" > "$work/Signatures.lean"
    lean "${args[@]}" -R "$work" -o "$work/Signatures.olean" "$work/Signatures.lean"
    printf 'module\npublic import Signatures\nimport Mathlib\n' > "$work/Compare.lean"
    ;;
  '')
    # Let Lean infer Field and NumberField on the rational scalar input.
    sed -i 's/@_root_[.]OAI[.]NumberTheory[.]RankCircuits[.]Zeta[.]RH ℚ :=$/_root_.OAI.NumberTheory.RankCircuits.Zeta.RH ℚ :=/' "$work/original"
    sed '/^\/-!/,$d' "$new" > "$work/Compare.lean"
    grep '^import ' "$service" >> "$work/Compare.lean"
    ;;
  *) echo 'unknown option' >&2; exit 2 ;;
esac
{
  echo 'import Lean'
  if [[ -z ${2:-} ]]; then
    echo 'namespace OAI.NumberTheory.BSD.RADCOM'
    # The full check elaborates the actual new proof once, under a shared name.
    awk '/^private theorem haarTraces([[:space:]]|$)/ {take=1; n++}
         /^public theorem Join[.]arithmetic([[:space:]]|$)/ {take=0}
         take
         END { if (n!=1 || take) exit 1 }' "$new"
    echo 'end OAI.NumberTheory.BSD.RADCOM'
  fi
  sed 's/^public theorem/theorem/;s/OAI.NumberTheory.BSD.RADCOM.Join\./OAI.NumberTheory.BSD.RADCOM.OldJoin./g' "$work/original"
  awk '
    NR==FNR {
      if (/^public theorem TPM[.]supply /) take=1
      else if (take && !NF) take=0
      else if (take) body=body "    " $0 "\n"
      next
    }
    /^\/-!/ { emit=1 }
    # The caller and the following arguments can share this line.
    emit && /(^|[ (])TPM[.]supply([ )]|$)/ {
      if (split($0, parts, /TPM[.]supply/) != 2) exit 1
      $0 = parts[1] "(\n" body "    )" parts[2]
      n++
    }
    /^private theorem haarTraces([[:space:]]|$)/ { helper=1; next }
    /^public theorem Join[.]arithmetic([[:space:]]|$)/ { helper=0 }
    emit && !helper { if (/@haarTraces([[:space:]]|$)/) uses++; print }
    END { if (n!=1 || !body || uses!=1) exit 1 }
  ' "$service" "$new"
  n=$(grep -Ec '^(public )?theorem ' "$new")
  sed "s/NUMBER_REDUCED/$n/" tools/join_compare.lean.in
} >> "$work/Compare.lean"
lean "${args[@]}" -R "$work" "$work/Compare.lean"
