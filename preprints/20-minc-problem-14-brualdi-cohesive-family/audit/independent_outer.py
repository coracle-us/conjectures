#!/usr/bin/env python3
"""Check the outer comparison in all orders n >= 4 (JSON for n = 4,...,21).

Usage: python3 independent_outer.py [directory]   (default: ./certs)
All arithmetic uses integers and fractions. No optimizer or other files required.
"""
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod
from pathlib import Path


def require(ok):
    if not ok:
        raise ValueError("Invalid certificate or insufficient margin")


def ratio(n):
    """per(X_*) / (n! / n^n), by inclusion-exclusion for derangements."""
    def der(m):
        return sum((-1)**i * (factorial(m) // factorial(i)) for i in range(m + 1))
    m = n - 1
    d, e = der(m), der(m - 1)
    b = Q(d + e, m*d + (m - 1)*e)
    return d * b**m * n**n / factorial(n)


def A(n, k):
    return Q(n**k * factorial(n-k), factorial(n))


@lru_cache(None)
def S(k):
    if not k:
        return 1
    return sum(comb(k-1, h-1)*(h-1)*S(k-h) for h in range(2, k+1))


def up(x):
    """Round sqrt(x) up on the 10^(-18) grid."""
    scale = 10**18
    return Q(isqrt((scale**2 * x) // 1) + 1, scale)


def tail(n, u, start, shift):
    """Bound sum from start through n of |H_k| / u^(shift/2), u = R^2."""
    squared = [Q(0)] * (n + 1)
    for j in range(1, n):
        # Elementary coefficients of j copies of n-j and n-j copies of -j.
        a = [1]
        for x in [n-j]*j + [-j]*(n-j):
            a = [c + x*v for c, v in zip(a + [0], [0] + a)]
        for k in range(start, n + 1):
            squared[k] = max(squared[k], Q(a[k]**2, (j*(n-j))**k))
    # squared[k] = n^k E_{n,k}^2
    return sum((up(s * u**(k-shift) * min(1, (A(n, k)*S(k))**2 / n**k))
                for k, s in enumerate(squared) if s), Q(0))


@lru_cache(None)
def moment(edges):
    """Average over Z and Z^T. None means zero and () means one."""
    rows = Counter(i for i, j in edges)
    cols = Counter(j for i, j in edges)
    if 1 in rows.values() or 1 in cols.values():
        return None
    mult = Counter(edges)
    keep = [(i, j) for i, j in edges if not (rows[i] == cols[j] == mult[i, j] == 2)]
    if not keep:
        return ()

    def ordered(g):
        # Try all row orders. For a fixed order just sort the column vectors.
        a = Counter(g)
        return min(tuple(sorted(tuple(a[i, j] for i in order) for j in {y for x, y in g}))
                   for order in permutations({x for x, y in g}))
    return min(ordered(keep), ordered([(j, i) for i, j in keep]))


def partitions(k, word=()):
    """Restricted growth words, with partition-lattice Möbius weights."""
    if len(word) == k:
        sizes = Counter(word).values()
        if 1 not in sizes:  # every omitted term has a vertex of degree one
            yield word, prod((-1)**(s-1) * factorial(s-1) for s in sizes)
    else:
        for x in range(max(word, default=-1) + 2):
            yield from partitions(k, word + (x,))


@lru_cache(None)
def sigma(k):
    result = Counter()
    for (r, u), (c, v) in product(partitions(k), repeat=2):
        key = moment(tuple(sorted(zip(r, c))))
        if key is not None:
            result[key] += u*v
    return {key: Q(value, factorial(k)) for key, value in result.items()}


@lru_cache(None)
def external_sum(edges):
    """Exclude the two external equalities. Retain absent external labels."""
    terms = []
    for row, col in product((0, 1), repeat=2):
        # If row=0, identify external rows 0,1. Likewise for col=0.
        g = tuple(sorted((row if i == 1 else i, col if j == 1 else j)
                         for i, j in edges))
        key = moment(g)
        if key is not None:
            free = len({0, row} - {i for i, j in g}) + len({0, col} - {j for i, j in g})
            terms.append((key, (-1)**(row+col), free))
    return terms


def subtract_block(residual, n, radius, denominator, block):
    weight, flags, squares = (block[k] for k in ('weight', 'flags', 'squares'))
    require(all(type(t) is int and 0 <= t <= 1 for edge in weight for t in edge))
    require(all(type(t) is int and 0 <= t <= 2 for f in flags for edge in f for t in edge))
    require(all(len(e) == 2 for f in [weight] + flags for e in f))
    require(all(len(a) == len(flags) and all(type(v) is int for v in a) for a in squares))
    require(all(2*len(f) + len(weight) <= 6 for f in flags))
    # Replace internal label 2 by 3 on the second copy, even on the diagonal.
    second = [[(3 if i == 2 else i, 3 if j == 2 else j) for i, j in f] for f in flags]
    for d in range(len(weight) + 1):
        factor = radius**d / (denominator**2 * n**(len(weight)-d))
        counts = Counter()
        for subset in combinations(weight, d):
            for i, f in enumerate(flags):
                for h in range(i + 1):
                    gram = sum(a[i]*a[h] for a in squares) * (1 if h == i else 2)
                    g = tuple(sorted([tuple(e) for e in list(subset) + f] + second[h]))
                    for key, sign, free in external_sum(g):
                        counts[key] += sign * n**free * gram
        for key, value in counts.items():
            residual[key] -= factor * value


def check(path, n, radius):
    data = json.loads(path.read_text())
    den = data['denominator']
    require(type(den) is int and den > 0)
    require(type(data['n']) is int and all(type(v) is int for v in data['radius']))
    require(data['n'] == n and data['radius'] == [radius.numerator, radius.denominator])
    residual = Counter({(): 1 - ratio(n)})
    for k in range(1, min(6, n) + 1):
        scale = A(n, k) * radius**k
        for key, value in sigma(k).items():
            residual[key] += scale * value
    for block in data['blocks']:
        subtract_block(residual, n, radius, den, block)
    constant = residual.pop(())
    cost = sum(map(abs, residual.values()))
    remainder = tail(n, radius**2, 7, 0)
    margin = constant - cost - remainder
    print(n, radius, 'constant', constant, 'cost', cost, 'tail', remainder,
          'margin', margin, 'floor(10^12 margin)', (10**12 * margin) // 1)
    require(margin > Q(1, 2000) > Q(1, 1200*(n-1)))


def analytic(n):
    u = Q(27, 25)**2 / (n-1)
    low_loss = 2*A(n, 3)/(3*n) + 3*A(n, 4)*u/8
    if n < 60:
        gamma = A(n, 2)/2 - low_loss - tail(n, u, 5, 2)
        margin = 1 + gamma*u - ratio(n)
        print(n, 'floor(10^12 margin)', (10**12 * margin) // 1)
        require(margin > Q(45, 10**6) > Q(1, 1200*(n-1)))
    else:
        # Each loss used here decreases for n >= 60, or is constant.
        high_loss = sum(up((A(n, k)*S(k))**2 * Q(11, 4*k)**k * u**(k-2))
                        for k in range(5, 20)) + Q(2*(2*20**2 + 4*20 + 6), 2**20)
        print('n >= 60: low loss <=', low_loss, 'high loss <=', high_loss)
        require(low_loss < Q(1, 50) and high_loss < Q(3, 100))
        require(Q(13, 25) + Q(1, 1200) < Q(9, 20) * Q(27, 25)**2)


if __name__ == '__main__':
    folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path('certs')
    small = (543, 510, 480, 450, 430, 410, 400, 390)
    for n in range(4, 22):
        radius = Q(small[n-4], 1000) if n <= 11 else Q(isqrt(10800**2 // (n-1)), 10000)
        check(folder / f'outer{n}.json', n, radius)
    for n in range(22, 61):
        analytic(n)
