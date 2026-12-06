#!/usr/bin/env bash
# Compile the Apéry-diagonal modules (Theorem C, Lean part) in dependency order, without Lake, inside any Lake
# project that provides Mathlib at the revision pinned in ../README.md.
#
#   MATHLIB_PROJECT=/path/to/project-with-mathlib bash apery/build.sh [Module ...]
#
# The shared modules Arithmetic, Whipple, Local, Scale, Blocks, Rows, Variation and D are compiled from ../lean.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
library="$src/../lean"
: "${MATHLIB_PROJECT:?set MATHLIB_PROJECT to a Lake project that depends on Mathlib}"
cd "$MATHLIB_PROJECT"
export LEAN_PATH="$src${LEAN_PATH:+:$LEAN_PATH}"
if (($# == 0)); then
  set -- AperyGrid AperyDiagonal AperyInputs AperyRecurrence AperyLucas AperyWronskian AperyReflection \
    AperyTables AperyPacking AperyCases AperyCartier AperyRank AperyScaleSeven AperyJet AperyVariation \
    AperyResidues AperyLastDigit AperyEndpointJet AperyEndpointSum AperyEndpointTerms \
    AperyEndpointValues AperyEndpointTail AperyObstruction AperyRightEdge AperyContiguous AperyContiguousSum \
    AperyPolynomialCheck AperyInteriorCoeff AperyJetExtraction AperyCartierDigit AperySecondScalar AperySecondBlocks \
    AperyContiguousTables AperyContiguousChecks{0..10} AperyContiguousData AperyContiguousCert AperyInteriorJet AperyFourth \
    Arithmetic Whipple Local Scale Blocks Rows Variation D AperyExpTransport AperyExpTrunc AperyLocalDigit AperyFirstCriterion \
    AperyDwork AperyInputReduction AperyBilateral AperySignedScale AperyCubicScale AperySignedInputs AperyGaussBlocks AperyGauss AperyUniform \
    AperyPrimitive AperySecondCriterion AperySecondUniform AperyBernoulli \
    AperyHarmonicDigit AperyHarmonicSums AperyHarmonicLift AperyHarmonicBernoulli AperyFactorialDigit \
    AperyRelativeDigit AperyScaledRows AperyUnitExpansion AperyUnitBlockDigit AperyInputTelescope AperySignedDigit AperyInputDigit \
    AperyPrimitiveScalar AperyHeightTwoReduction AperyBilateralRec AperyTransportTwo AperyResidueTwo \
    AperySquareBlock AperyLogBlocks AperyLiftCriterion AperyLiftTest AperyBounded \
    AperyLiftEdge AperyLiftGamma AperyLiftGammaShift AperyLiftTelescoping \
    AperyLiftTerms AperyLiftLocal AperyLiftAuxiliary AperyLiftPolynomial \
    AperyLiftEvaluation AperyLiftWeights AperyLiftWeightedSums \
    AperyLiftCyclotomic AperyLiftData AperyLiftFactor AperyLiftDeformation AperyLiftTransfer AperyLiftEndpoints \
    AperyLiftModel AperyLiftSpecialization AperyLiftApplication AperyLiftCombine AperyLiftAssembly AperyHeightTwo \
    AperyTowerGain AperyTowerEndpoint AperyTowerTriangular AperyTowerTransport AperyTowerPure \
    AperyTowerMatrix AperyTowerDeterminant AperyTowerOrbit \
    AperyTowerRank AperyTowerInterior AperyTowerTrace AperyTowerRecursion AperyTowerOrbitGain \
    AperyTowerReduction AperyTowerObstruction AperyTowerHarmonic AperyTowerEndpointDigit AperyTowerBilateral \
    AperyTowerSamples AperyTowerFirstMatrix AperyTowerPrefactor AperyTowerPrefactorEval \
    AperyTowerR14 AperyTowerSummation AperyTowerPromotion AperyTowerFractions \
    AperyTowerSevenRank AperyTowerSevenPromotion AperyTowerDescent AperyTowerRelative \
    AperyTowerPrefixDigit AperyTowerLipschitz AperyTowerTraceGain \
    AperyTowerPair AperyTowerFinite AperyTowerSevenThird AperyTowerSign AperyTowerEquivalence AperyTowerBlocks \
    AperyTowerSubdivision AperyTowerDigitPrefix AperyTowerTree AperyTowerTreeOrigin AperyTowerTreeBounds AperyTowerTreeInduction \
    AperyTowerPropagation AperyTowerThird AperyTowerScalar AperyTowerR13Multiple AperyTowerR13Boundary \
    AperyTowerR13Taylor AperyTowerR13Harmonic AperyTowerR13Shift AperyTowerR13Unit AperyTowerR13Partition \
    AperyTowerR13Arguments AperyTowerR13Linear AperyTowerR13Factors AperyTowerR13 \
    AperyTowerR13Rational AperyTowerR13Product AperyTowerR13Vector \
    AperyTowerFarReflection AperyTowerFarInput AperyTowerFarBlock AperyTowerBilateralReduction AperyTowerWronskianReduction \
    AperyTowerTerminating AperyTowerTerminatingSums AperyTowerTerminatingPrefactor AperyTowerVectorMap \
    AperyTowerSeriesVector AperyTowerLocalMass AperyTowerSeriesEdge AperyTower \
    AperyIterateTransport AperyIterate \
    AperyLagrange AperyLagrangeIterates
fi
for module in "$@"; do
  echo "== $module"
  case "$module" in
    Arithmetic|Whipple|Local|Scale|Blocks|Rows|Variation|D)
      lake env lean -j1 -M 8500 --root="$library" -o "$src/$module.olean" "$library/$module.lean" ;;
    *) lake env lean -j1 -M 8500 --root="$src" -o "$src/$module.olean" "$src/$module.lean" ;;
  esac
done
