#!/usr/bin/env bash
# Run this from any unpacked copy. All writes go in a new scratch directory.
set -euo pipefail
cd "$(dirname "$0")"
dir=$(mktemp -d "${TMPDIR:-/tmp}/four-move-replay.XXXXXXXX")
mkdir "$dir/FourMove" "$dir/review"
cp review/*.py review/*.lean "$dir/review/"
cp FourMove/*.lean "$dir/FourMove/"
cp lean-toolchain lake-manifest.json lakefile.toml FourMove.lean Audit.lean check.py paper_checks.py outcomes.cpp "$dir/"
cd "$dir"
test ! -e .lake
echo 'Source-only copy in a fresh directory. No build cache copied.'
lean --version
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|partial|extern|implemented_by|native_decide|bv_decide|ofReduceBool|trustCompiler|sorryAx)([^[:alnum:]_]|$)' FourMove/*.lean review/*.lean *.lean; then
  echo 'Review forbidden token' >&2
  exit 1
fi
echo 'Lean source scan passed.'
lake build
lake env lean Audit.lean > audit.txt
cat audit.txt
test "$(grep -c 'depends on axioms' audit.txt)" -eq 5
for name in triple family extension_rule balance damage; do
  grep -Fxq "'FourMove.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.txt
done
echo 'Five axiom lists verified.'
lake env leanchecker FourMove
echo 'Lean checker replay passed.'
echo 'Additional independent statement and proof checks'
lake env lean review/Phase.lean
lake env lean -o .lake/build/lib/lean/Bridge.olean review/Bridge.lean
lake env lean review/SemanticAudit.lean
python3 --version
(cd review && python3 -E -B symbolic.py && python3 -E -B families.py && python3 -E -B finite.py && python3 -I -B circles.py)
python3 -E -B paper_checks.py
python3 -I -B check.py --bound 29 --family 24 --extensions 18
c++ --version
c++ -O3 -std=c++17 -Wall -Wextra -Werror outcomes.cpp -o outcomes
./outcomes 29 | tee small.txt
grep -Fq 'd<=29 primitive=22619 h>0=960 e>0=69 ' small.txt
./outcomes 96 | tee large.txt
grep -Fxq 'd<=96 primitive=3088691 h>0=233153 e>0=79258 max_outcome_period=5756171 max_h/p=1/12 attaining=13' large.txt
echo 'PASS. Lean build, axiom audit, exact Grundy and independent binary checks completed.'
