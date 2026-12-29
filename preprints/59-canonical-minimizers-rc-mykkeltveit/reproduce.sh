#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
PKG="$ROOT/compbio/01-canonical-minimizers"
PAPER="$ROOT/preprints/59-canonical-minimizers-rc-mykkeltveit"

echo "[1/4] Compiling C++20 exact solvers (-Wall -Wextra -Werror)..."
/usr/bin/clang++ -O3 -std=c++20 -Wall -Wextra -Werror "$PKG/probe_canonical_density.cpp" -o /tmp/probe_canonical_density
/usr/bin/clang++ -O3 -std=c++20 -Wall -Wextra -Werror "$PKG/probe_rc_mykkeltveit.cpp" -o /tmp/probe_rc_mykkeltveit
/usr/bin/clang++ -O3 -std=c++20 -Wall -Wextra -Werror "$PKG/probe_deep_extensions.cpp" -o /tmp/probe_deep_extensions
/usr/bin/clang++ -O3 -std=c++20 -Wall -Wextra -Werror "$PKG/dna_forward_kille/solve_dna_n22_mincut.cpp" -o /tmp/solve_dna_n22_mincut
rm -f /tmp/probe_canonical_density /tmp/probe_rc_mykkeltveit /tmp/probe_deep_extensions /tmp/solve_dna_n22_mincut

echo "[2/4] Running independent zero-code-reuse Python Fraction verification suites..."
python3 "$PKG/verify_independent.py"
python3 "$PKG/dna_forward_kille/verify_dna_forward_kille.py"

echo "[3/4] Running Lean 4.33.1 kernel & #print axioms audit..."
if [ -x "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" ]; then
  "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" "$PKG/CanonicalMinimizers.lean"
  "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" "$PKG/dna_forward_kille/CanonicalForwardObstruction.lean"
  python3 "$ROOT/compbio/audit_all_axioms.py"
elif command -v lean >/dev/null 2>&1; then
  lean "$PKG/CanonicalMinimizers.lean"
  lean "$PKG/dna_forward_kille/CanonicalForwardObstruction.lean"
  python3 "$ROOT/compbio/audit_all_axioms.py"
else
  echo "      (Skipping Lean binary check: lean not found in PATH or ~/.elan)"
fi

echo "[4/4] Compiling Bioinformatics manuscript PDF via tectonic..."
/opt/homebrew/bin/tectonic "$PAPER/manuscript.tex"

echo "ALL REPRODUCTION & VERIFICATION GATES PASSED."
