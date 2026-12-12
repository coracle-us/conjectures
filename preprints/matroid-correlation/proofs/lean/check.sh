#!/bin/bash
# Clean direct build. The only inputs beyond these sources are the indicated
# Lean toolchain and prebuilt dependencies in PKGROOT. No package downloads.
set -euo pipefail
cd "$(dirname "$0")"
PKGROOT="${PKGROOT:-$PWD/.lake/packages}"
if [[ ! -f "$PKGROOT/mathlib/.lake/build/lib/lean/Mathlib/Combinatorics/Matroid/Basic.olean" ]]; then
    echo "Set PKGROOT to the .lake/packages of a compiled mathlib v4.33.1 project." >&2
    exit 1
fi
lean --version
if [[ -e "$PKGROOT/mathlib/.git" ]]; then
    rev=$(git -C "$PKGROOT/mathlib" rev-parse HEAD)
    printf 'mathlib %s\n' "$rev"
    [[ "$rev" == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
fi
out=$(mktemp -d "$PWD/build.XXXXXXXX")
printf 'Fresh build directory %s\n' "$out"
export LEAN_PATH="$out"
for p in "$PKGROOT"/*; do
    if [[ -d "$p/.lake/build/lib/lean" ]]; then export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; fi
done
for mod in Imports Scalar Potential Rectangle Swap Energy Basis Tiles Colors Moves Balance Correlation Palette Spectrum Field Representation Lift Blocks Counts Odds Copies Weights Constants Through Orbit Sheet Residual Shift PairSpace Extremes Crossed Inventory Family Ladder Chromatic TestEnergy Covariance OnePort DoublePort; do
    printf 'Checking %s\n' "$mod"
    lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
done
lean -t0 -DwarningAsError=true Kernel.lean
if [[ "${1:-}" == "--replay" ]]; then
    leanchecker --fresh -v DoublePort
    echo 'Fresh replay passed.'
fi
echo 'All requested checks passed.'
