"""Distributions of the 8 Class 69 patterns over involutions, n <= 10 (pure Python, slow but simple)."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from identify_class69 import occ
from collections import Counter

PATS = [('12', {(0,2),(1,0),(1,1),(2,1)}), ('12', {(0,1),(1,1),(1,2),(2,0)}),
        ('12', {(0,1),(1,0),(1,1),(2,2)}), ('12', {(0,0),(1,1),(1,2),(2,1)}),
        ('21', {(0,2),(1,0),(1,1),(2,1)}), ('21', {(0,1),(1,1),(1,2),(2,0)}),
        ('21', {(0,1),(1,0),(1,1),(2,2)}), ('21', {(0,0),(1,1),(1,2),(2,1)})]

def involutions(n):
    def rec(free, p):
        if not free: yield tuple(p[1:]); return
        a = free[0]; rest = free[1:]
        p[a] = a; yield from rec(rest, p)
        for k, b in enumerate(rest):
            p[a], p[b] = b, a; yield from rec(rest[:k] + rest[k+1:], p); p[b] = 0
        p[a] = 0
    yield from rec(list(range(1, n+1)), [0]*(n+1))

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    table = {k: [] for k in range(8)}
    for n in range(1, N+1):
        I = list(involutions(n))
        for k, (t, R) in enumerate(PATS):
            table[k].append(tuple(sorted(Counter(occ(p, t, R) for p in I).items())))
    groups = {}
    for k in range(8): groups.setdefault(tuple(table[k]), []).append(k)
    for sig, ks in groups.items():
        print("patterns", ks, [PATS[k][0] + str(sorted(PATS[k][1])) for k in ks])
        print("   n=%d dist:" % N, dict(sig[-1]))
