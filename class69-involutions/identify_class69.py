"""Identify the Class 69 mesh patterns (Su-Kitaev-Zhang numbering, arXiv 2605.19429) without the
pictures: enumerate all 1024 length-2 mesh patterns and keep those whose distribution over S_n,
n<=7, matches the Class 69 row of that paper's Appendix B table.
Pattern = (tau, R): tau in {'12','21'}, R a set of boxes (i,j), i = column (0 left of first entry,
1 between, 2 right of second), j = row (0 below the smaller value, 1 between, 2 above the larger)."""
from itertools import permutations, product
from collections import Counter

def occ(perm, tau, R):
    n = len(perm); c = 0
    for a in range(n):
        for b in range(a+1, n):
            x, y = perm[a], perm[b]
            if (x < y) != (tau == '12'): continue
            lo, hi = min(x, y), max(x, y); ok = True
            for k in range(n):
                if k == a or k == b: continue
                i = 0 if k < a else (1 if k < b else 2)
                v = perm[k]; j = 0 if v < lo else (1 if v < hi else 2)
                if (i, j) in R: ok = False; break
            if ok: c += 1
    return c

def dist(n, tau, R, perms=None):
    perms = perms if perms is not None else permutations(range(1, n+1))
    return tuple(sorted(Counter(occ(p, tau, R) for p in perms).items()))

def poly(coeffs):  # coeffs from highest power: q^d ... q^0 -> {k: count}
    d = len(coeffs) - 1
    return tuple(sorted((d - i, c) for i, c in enumerate(coeffs) if c))

CLASS69 = {4: poly([1, 6, 9, 8]), 5: poly([1, 10, 26, 41, 42]),
           6: poly([1, 15, 60, 136, 243, 265]), 7: poly([1, 21, 120, 365, 887, 1690, 1956])}
BOXES = [(i, j) for i in range(3) for j in range(3)]

if __name__ == "__main__":
    # sanity: descents (21 with middle column shaded) give Eulerian numbers
    assert dist(4, '21', {(1, 0), (1, 1), (1, 2)}) == poly([1, 11, 11, 1])
    cands = [(t, frozenset(b for b, s in zip(BOXES, bits) if s))
             for t in ('12', '21') for bits in product((0, 1), repeat=9)]
    for n in (4, 5, 6, 7):
        P = list(permutations(range(1, n+1)))
        cands = [(t, R) for t, R in cands if dist(n, t, R, P) == CLASS69[n]]
        print("n =", n, "matches:", len(cands))
    for t, R in cands: print(t, sorted(R))
