#!/usr/bin/env bash
# Compile the modules in lean/ in dependency order, without Lake, inside any Lake project that provides Mathlib
# at the revision pinned in README.md (for example a checkout of google-deepmind/formal-conjectures).
#
#   MATHLIB_PROJECT=/path/to/project-with-mathlib bash scripts/build.sh
#
# Each module is compiled with `lake env lean` from that project; the .olean files are written next to the sources.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")/.." && pwd)
src="$here/lean"
: "${MATHLIB_PROJECT:?set MATHLIB_PROJECT to a Lake project that depends on Mathlib}"
export LEAN_PATH="$src${LEAN_PATH:+:$LEAN_PATH}"
cd "$MATHLIB_PROJECT"
for m in Whipple Arithmetic Local Blocks Rows Scale Variation D DLow Units MixedWhipple Bivariate; do
  echo "== $m"
  lake env lean --root="$src" -o "$src/$m.olean" "$src/$m.lean"
done
echo "All modules compiled. Axioms of the main theorems are printed above by #print axioms."
