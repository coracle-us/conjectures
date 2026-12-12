"""Supplementary tests for independent_outer.py. No optimization or random inputs.

Directly evaluate the unreduced expressions on a nonsymmetric family, using
row and column types to combine identical tuples. This is a consistency test.
The proof uses independent_outer.py alone.
"""
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, isqrt, prod
from pathlib import Path

import independent_outer as verifier


G = ((-2, -1, -2, 5, 0), (1, 0, 1, -2, 0), (3, 0, -1, -2, 0),
     (-2, 1, 2, -1, 0), (0, 0, 0, 0, 0))
TYPES = range(5)


def check(ok):
    if not ok:
        raise ArithmeticError("sanity test failed")


def direct_matchings(m, L):
    # Process real rows individually. Choose no edge, or a still unused column.
    state = {(0, 0, 0, 0, 0): 1}
    for i, copies in enumerate(m):
        for _ in range(copies):
            updated = Counter(state)
            for counts, value in state.items():
                if sum(counts) == 6:
                    continue
                for j, used in enumerate(counts):
                    x = (m[j] - used) * G[i][j]
                    if x:
                        after = list(counts)
                        after[j] += 1
                        updated[tuple(after)] += x * value
            state = updated
    return [Q(sum(v for c, v in state.items() if sum(c) == k), L**k)
            for k in range(7)]


def direct_block(w, m, L, R, block, D):
    n = sum(m)
    pairs = [(a, b, m[a]*(m[b] - int(a == b))) for a, b in product(TYPES, repeat=2)
             if m[a] > 0 and m[b] > int(a == b)]
    degree = max(map(len, block['flags']))
    total = 0
    for a, b, mult1 in pairs:
        for c, d, mult2 in pairs:
            def eval_flag(f):
                use_row = any(i == 2 for i, j in f)
                use_col = any(j == 2 for i, j in f)
                value = 0
                for r in TYPES if use_row else (0,):
                    for t in TYPES if use_col else (0,):
                        count = (m[r] if use_row else 1)*(m[t] if use_col else 1)
                        value += count * prod(w[(a,b,r)[i]][(c,d,t)[j]] for i,j in f)
                return value * L**(degree-len(f))
            values = [eval_flag(f) for f in block['flags']]
            weight = prod(L*R.denominator + n*R.numerator*w[(a,b)[i]][(c,d)[j]]
                          for i,j in block['weight'])
            sos = sum(sum(x*y for x,y in zip(row, values))**2 for row in block['squares'])
            total += mult1 * mult2 * weight * sos
    return Q(total, D**2 * L**(2*degree) * (n*R.denominator*L)**len(block['weight']))


def evaluate(n, folder):
    data = json.loads((folder / f'outer{n}.json').read_text())
    q, r = divmod(n, 4)
    m = (q, q, q, q, r)
    L, R = 8*q, Q(*data['radius'])
    check(all(sum(a) == 0 for a in list(G) + list(zip(*G))))
    check(sum(m[i]*m[j]*G[i][j]**2 for i,j in product(TYPES, repeat=2)) == L**2)
    check(all(Q(1,n) + R*e/L >= 0 for row in G for e in row))
    orientations = (G, tuple(zip(*G)))

    @lru_cache(None)
    def value(key):
        check(key is not None)
        if key == ():
            return Q(1)
        degree = sum(map(sum, key))
        total = 0
        for w in orientations:
            for labels in product(TYPES, repeat=len(key[0])):
                count = prod(m[r] for r in labels)
                for col in key:
                    count *= sum(m[c]*prod(w[r][c]**h for r,h in zip(labels, col))
                                 for c in TYPES)
                total += count
        x = Q(total, 2*L**degree)
        check(abs(x) <= 1)
        return x

    direct = direct_matchings(m, L)
    for k in range(1, 7):
        check(sum(value(key)*x for key, x in verifier.sigma(k).items()) == direct[k])
    for block in data['blocks']:
        poly = Counter()
        verifier.subtract_block(poly, n, R, data['denominator'], block)
        reduced = -sum(value(key)*x for key, x in poly.items())
        raw = sum(direct_block(w, m, L, R, block, data['denominator']) for w in orientations)/2
        check(reduced == raw and raw >= 0)
    print('direct matchings and each weighted square block agree for n =', n, flush=True)


def reference_and_tail(folder):
    d = [1, 0]
    for j in range(2, 61):
        d.append((j-1)*(d[-1]+d[-2]))
    # [z^k]exp((z-1)e^z+1) by multiplying out powers of the exponent.
    weights = [Q(0)]*60
    power = [Q(1)] + [Q(0)]*59
    for h in range(30):
        weights = [a + b/factorial(h) for a,b in zip(weights, power)]
        power = [sum((power[i]*Q(k-i-1, factorial(k-i)) for i in range(k-1)), Q(0))
                 for k in range(60)]
    S = [w*factorial(k) for k, w in enumerate(weights)]
    check(all(s == verifier.S(k) for k, s in enumerate(S)))
    for n in range(4, 60):
        m = n-1
        t = Q((m-1)*d[m-1], m*d[m] + (m-1)*d[m-1])
        a, b = (1-t)/m, (m-1+t)/(m*(m-1))
        p = t*b**m*d[m] + a**2*b**(m-1)*d[n]
        check(verifier.ratio(n) == p*n**n/factorial(n))
        if n < 22:
            data = json.loads((folder / f'outer{n}.json').read_text())
            u, start, shift = Q(*data['radius'])**2, 7, 0
        else:
            u, start, shift = Q(27**2, 25**2*(n-1)), 5, 2
        lower = Q(0)
        for k in range(start, n+1):
            def squared_norm(j):
                coeff = sum(comb(j,h)*comb(n-j,k-h)*(n-j)**h*(-j)**(k-h)
                            for h in range(k+1))
                return Q(coeff**2, (n*j*(n-j))**k)
            squared = max(map(squared_norm, range(1, n//2+1)))
            factor = min(n**k, (Q(n**k, prod(range(n-k+1, n+1)))*S[k])**2)
            x = factor*squared*u**(k-shift)
            lower += Q(isqrt((10**40*x.numerator)//x.denominator), 10**20)
        check(0 <= verifier.tail(n,u,start,shift) - lower <= Q(101*n,10**20))
    print('independent derangement, partition and tail formulas agree for all finite orders')


if __name__ == '__main__':
    reference_and_tail(Path(sys.argv[1]))
    for n in range(4, 22):
        evaluate(n, Path(sys.argv[1]))
