#!/usr/bin/env bash
# Compile the Theorem B modules in dependency order and print the axioms of the main theorems
# (TheoremB.main, TheoremB.taylor). The modules depend only on Mathlib; all outputs go to theorem-b/.build/.
#
#   MATHLIB_PROJECT=/path/to/project-with-mathlib bash theorem-b/build.sh [Module ...]
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
lib="$src/.build"
mkdir -p "$lib"
: "${MATHLIB_PROJECT:?set MATHLIB_PROJECT to a Lake project that depends on Mathlib}"
cd "$MATHLIB_PROJECT"
export LEAN_PATH="$lib${LEAN_PATH:+:$LEAN_PATH}"
if [[ "$#" -eq 0 ]]; then
  set -- Foundations Framing Analysis Primitives Cartier Branch A372214Case Series Representation Anchors Polarization Special Two Family Reduction Sym Polylog Exponential Coordinates Transport Descent FactorPath Products Atoms Assembly TheoremB Checks Audit
fi
for m in "$@"; do
  echo "== $m"
  lake env lean -j1 -M 8500 --root="$src" -o "$lib/$m.olean" "$src/$m.lean"
done
