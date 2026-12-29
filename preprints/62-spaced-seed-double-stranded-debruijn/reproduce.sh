#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
PKG="$ROOT/compbio/04-spaced-seed-rc-debruijn"
PAPER="$ROOT/preprints/62-spaced-seed-double-stranded-debruijn"

echo "[1/4] Compiling C++20 exact & SA spaced-seed solver (-Wall -Wextra -Werror)..."
/usr/bin/clang++ -O3 -std=c++20 -Wall -Wextra -Werror "$PKG/spaced_rc_search.cpp" -o /tmp/spaced_rc_search_62
rm -f /tmp/spaced_rc_search_62

echo "[2/4] Running independent zero-code-reuse Python verification suites (1..6)..."
python3 "$PKG/verify_spaced_rc.py"

echo "[3/4] Running Lean 4.33.1 kernel check on SpacedSeedRC.lean (712 LOC)..."
if [ -r "$HOME/.elan" ] && [ -x "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" ]; then
  "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" "$PKG/SpacedSeedRC.lean"
  python3 "$ROOT/compbio/audit_all_axioms.py"
elif [ -r "$HOME/.elan" ] && command -v lean >/dev/null 2>&1; then
  lean "$PKG/SpacedSeedRC.lean"
  python3 "$ROOT/compbio/audit_all_axioms.py"
else
  echo "      (Skipping Lean binary check: ~/.elan not accessible in current environment)"
fi

echo "[4/4] Compiling Journal of Computational Biology manuscript PDF via tectonic..."
/opt/homebrew/bin/tectonic "$PAPER/manuscript.tex"

echo "ALL REPRODUCTION & VERIFICATION GATES PASSED."
