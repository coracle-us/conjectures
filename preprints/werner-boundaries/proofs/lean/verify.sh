#!/bin/sh
# Whole-stack replay. No log files are overwritten.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
mkdir -p .lake
if [ ! -e .lake/packages ]; then
    case "${PACKAGES:-}" in
        /*) ln -s "$PACKAGES" .lake/packages ;;
        *) printf '%s\n' 'Supply the absolute cache path as PACKAGES.' >&2; exit 2 ;;
    esac
fi
test -d .lake/packages/mathlib
for name in . physical kernel twirl lift production projection classification designs attainment marginals rational intervals
do
    cd "$name"
    if [ "$name" != . ]; then
        mkdir -p .lake
        if [ ! -e .lake/packages ]; then
            ln -s ../../.lake/packages .lake/packages
        fi
        test -d .lake/packages/mathlib
    fi
    printf '\nChecking %s\n' "$name"
    python3 -B check.py
done
