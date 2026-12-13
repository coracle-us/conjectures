"""Check the archived Lean replay and finite identities, using Python 3.10+.

This program reads the replay logs. To rebuild the proof, use lean/check.py.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent / "lean"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def inventory(log):
    text = (ROOT / log).read_text(encoding="utf-8")
    sources = [*ROOT.glob("*.lean"), *(ROOT / "PhaseOne").rglob("*.lean")]
    inputs = sources + [ROOT / x for x in ("check.py", "lean-toolchain", "lake-manifest.json", "lakefile.toml")]
    expected = sorted((sha256(x.read_bytes()).hexdigest(), x.relative_to(ROOT).as_posix()) for x in inputs)
    actual = sorted(re.findall(r"^SHA256 ([0-9a-f]{64}) (.+)$", text, re.M))
    check(expected == actual, f"Source digest mismatch in {log}")
    modules = sorted(".".join(x.relative_to(ROOT).with_suffix("").parts) for x in sources)
    check(len(modules) == 16, "Module count")
    check(sorted(re.findall(r"^replaying ([\w.]+)$", text, re.M)) == modules, f"Missing replay in {log}")
    rows = sorted(re.findall(r"^MODULE ([\w.]+) CONSTANTS (\d+) THEOREMS (\d+) FULL (\d+)$", text, re.M))
    check([x[0] for x in rows] == modules, f"Missing module audit in {log}")
    check([sum(int(x[i]) for x in rows) for i in (1, 2)] == [241, 198], "Declaration count")
    for token in ("Lean (version 4.33.1,", "lake build EXIT 0", "AXIOM UNION OK",
                  "Exact union [propext, Classical.choice, Quot.sound].",
                  "KERNEL REPLAY 16 modules", "leanchecker EXIT 0"):
        check(token in text, f"{token} absent from {log}")
    deps = sorted(line for line in text.splitlines() if line.startswith("DEPENDENCY "))
    check(len(deps) == 9, "Dependency list")
    return actual, rows, deps


def constants():
    a, radius = F(13, 50), F(2, 3)
    check((2 + a*a)/16 <= 2*a*a, "Carrier bound")
    pointwise = radius/4
    check(2*pointwise == F(1, 3), "Coordinate displacement")
    image = a + radius/4 + 2*pointwise*radius
    check(image == F(146, 225) and radius-image > F(1, 100), "Ball inclusion")
    check(F(1, 4) + 4*pointwise == F(11, 12), "Lipschitz constant")


def endpoint(N):
    """Direct tests of the endpoint expansion and both weighted energies."""
    previous = []
    endpoint_sum = F(0)
    product = F(1)
    for ell in range(min(N, 9)):
        # B(t) = binom(t,ell) binom(t-N,ell), using generalized binomials.
        q = [(-1)**ell * comb(t, ell) * comb(N + ell - 1 - t, ell)
             if t < N else 0 for t in range(N + ell)]
        for _ in range(ell):
            q = [b-a for a, b in zip(q, q[1:])]
        check(q[0] == (-1)**ell * comb(N-1, ell), "Endpoint value")
        for p in previous:
            check(sum(a*b for a, b in zip(p, q)) == 0, "Orthogonality")
        previous.append(q)
        norm = sum(a*a for a in q)
        check(norm == comb(2*ell, ell) * comb(N+ell, 2*ell+1), "Squared norm")
        for p in (q, q[::-1]):
            energy = N*p[-1]**2 + sum(j*(p[j]-p[j-1])**2 for j in range(1, N))
            check(energy == (2*ell+1)*norm, "Weighted energy")
        endpoint_sum += F(q[0]**2, norm)
        product *= F(N-ell-1, N+ell)
        check(endpoint_sum == 1-product, "Endpoint telescoping")


if __name__ == "__main__":
    check(inventory("AUDIT.log") == inventory("CLEAN.log"), "Different runs")
    print("Matched 20 source digests and both archived 16-module replay inventories.")
    constants()
    for length in range(1, 65):
        endpoint(length)
    print("Exact contraction constants and finite endpoint tests passed for lengths 1 to 64.")
