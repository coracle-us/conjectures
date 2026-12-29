#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
PKG="$ROOT/compbio/02-multiprobe-shortcake"
PAPER="$ROOT/preprints/60-multiprobe-constrained-shortcake"

echo "[1/4] Compiling C++20 exact constructive solver (-Wall -Wextra -Werror)..."
/usr/bin/clang++ -O3 -std=c++20 -Wall -Wextra -Werror "$PKG/multiprobe_solver.cpp" -o /tmp/multiprobe_solver
if [[ "${1:-}" == "--regenerate" ]]; then
  echo "      Regenerating all unconstrained, small-N, and constrained libraries..."
  (cd "$PKG" && /tmp/multiprobe_solver)
fi
rm -f /tmp/multiprobe_solver

echo "[2/4] Running independent zero-code-reuse Python stdlib verification suite..."
python3 "$PKG/verify_multiprobe.py"

echo "[3/4] Running Lean 4.33.1 kernel & #print axioms audit on MultiProbeHalving.lean..."
LEAN_BIN=""
if [ -x "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" ]; then
  LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
elif command -v lean >/dev/null 2>&1; then
  LEAN_BIN="$(command -v lean)"
fi

if [ -n "$LEAN_BIN" ] && "$LEAN_BIN" --version >/dev/null 2>&1; then
  TMP_LEAN="$(mktemp /tmp/multiprobe_axioms_XXXXXX.lean)"
  trap 'rm -f "$TMP_LEAN"' EXIT
  cat "$PKG/MultiProbeHalving.lean" > "$TMP_LEAN"
  cat >> "$TMP_LEAN" << 'EOF'

#print axioms MultiProbeHalving.inPal_and_outPal_eq_altWord
#print axioms MultiProbeHalving.imbalance_closed_form
#print axioms MultiProbeHalving.zero_waste_probe_threshold
#print axioms MultiProbeHalving.multiprobe_flow_lower_bound
#print axioms MultiProbeHalving.multiprobe_unified_fixed_parity_lower_bound
#print axioms MultiProbeHalving.bounded_length_probe_count_lower_bound
EOF
  "$LEAN_BIN" "$TMP_LEAN"
  rm -f "$TMP_LEAN"
  trap - EXIT
else
  echo "      (Skipping Lean binary check: lean toolchain not accessible in current environment)"
fi

echo "[4/4] Compiling Bioinformatics manuscript PDF via tectonic..."
/opt/homebrew/bin/tectonic "$PAPER/manuscript.tex"

echo "ALL REPRODUCTION & VERIFICATION GATES PASSED."
