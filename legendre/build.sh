#!/usr/bin/env bash
# Compile the Legendre-power modules in dependency order and print the axioms of the main theorems.
#
#   MATHLIB_PROJECT=/path/to/project-with-mathlib bash legendre/build.sh
#
# Arithmetic and Blocks are compiled from ../lean; all outputs go to legendre/.build/.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo="$src/../lean"
lib="$src/.build"
mkdir -p "$lib"
: "${MATHLIB_PROJECT:?set MATHLIB_PROJECT to a Lake project that depends on Mathlib}"
cd "$MATHLIB_PROJECT"
export LEAN_PATH="$lib${LEAN_PATH:+:$LEAN_PATH}"
for m in Arithmetic Blocks; do
  lake env lean -j1 --root="$repo" -o "$lib/$m.olean" "$repo/$m.lean"
done
if [[ "$#" -eq 0 ]]; then
  set -- LegendrePowers LegendreMoments LegendreDescent LegendrePrime LegendreShift \
    LegendreShiftTwo LegendreDifference LegendreThree LegendreSeries LegendreBala LegendreAudit
fi
for m in "$@"; do
  echo "== $m"
  lake env lean -j1 --root="$src" -o "$lib/$m.olean" "$src/$m.lean"
done
