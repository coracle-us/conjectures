"""Exact verification of the outer bound on a single sphere at every order.

Run python3 -B verify/outer.py from the article directory.
Only Python's standard library and the supplied 18 integer certificates are used.
No search, eigenvalue computation or approximate comparison occurs here.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import comb, factorial, isqrt, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O so that comparisons are checked.")

HERE = Path(__file__).resolve().parents[1] / "certs"
SMALL = (543, 510, 480, 450, 430, 410, 400, 390)


def up(x):
    """Upper grid endpoint for the square root of a nonnegative rational."""
    grid = 10**12
    assert x >= 0
    a, b = grid**2*x.numerator, x.denominator
    u = isqrt(a//b)
    u += int(u*u*b < a)
    assert (u == 0 or (u-1)**2*b < a) and a <= u*u*b
    return F(u, grid)


def reference(n):
    """Return p_* divided by n!/n^n, checking stationarity arithmetically."""
    m = n-1
    d = [1]
    for i in range(1, n+1):
        d.append(i*d[-1]+(-1)**i)
    den = m*d[m]+(m-1)*d[m-1]
    t, a, b = F((m-1)*d[m-1], den), F(d[m], den), F(d[m]+d[m-1], den)
    assert t+m*a == a+(m-1)*b == 1 and 0 < t <= a <= b
    p = b**m*d[m]
    assert p == t*p+a*a*b**(m-1)*d[n] < F(d[n], m**n)
    return p*F(n**n, factorial(n))


def A(n, k):
    return F(n**k * factorial(n-k), factorial(n))


@cache
def S(k):
    if not k:
        return 1
    return sum(comb(k-1, j-1)*(j-1)*S(k-j) for j in range(2, k+1))


def extremes(n):
    """Compute E_{n,k}^2. Use the differential equation for the two-value product."""
    values = [F(0)]*(n+1)
    for j in range(1, n//2+1):
        a = j*(n-j)
        # G = (1+(n-j)z)^j (1-jz)^(n-j).
        # (1 + (n-2j)z - a z^2) G' = -na z G.
        c = [1, 0]
        for k in range(2, n+1):
            w = (2*j-n)*(k-1)*c[-1] - a*(n-k+2)*c[-2]
            assert w % k == 0
            c.append(w//k)
            values[k] = max(values[k], F(c[k]**2, (n*a)**k))
    assert values[2] == F(1, 4)
    return values


def remainder(n, u, start):
    """Absolute tail for the normalized permanent, with u the squared radius."""
    E2 = extremes(n)
    return sum(up(E2[k]*u**k*min(n**k, (A(n, k)*S(k))**2))
               for k in range(start, n+1))


@cache
def canonical(edges):
    """Unrestricted graph sum, averaged at Z and its transpose.

    None denotes a vanishing moment. () denotes the constant one.
    Isolated vertices have already been counted.
    """
    if not edges:
        return ()
    rows = Counter(i for i, j in edges)
    cols = Counter(j for i, j in edges)
    if 1 in rows.values() or 1 in cols.values():
        return None
    mult = Counter(edges)
    pairs = {(i, j) for (i, j), m in mult.items() if m == rows[i] == cols[j] == 2}
    if pairs:
        return canonical(tuple(e for e in edges if e not in pairs))
    # A list of column vectors, sorted for each possible ordering of the rows.
    # Only orientations with the smaller row count need to be tried.
    encodings = []
    if len(rows) <= len(cols):
        for order in permutations(rows):
            encodings.append(tuple(sorted(tuple(mult[i, j] for i in order) for j in cols)))
    if len(cols) <= len(rows):
        for order in permutations(cols):
            encodings.append(tuple(sorted(tuple(mult[i, j] for j in order) for i in rows)))
    return min(encodings)


def signed_cycles(k):
    """Use every derangement of the slots, counting cyclic orders literally."""
    for perm in permutations(range(k)):
        if any(index == value for index, value in enumerate(perm)):
            continue
        labels = [-1]*k
        sign = 1
        for start in range(k):
            if labels[start] >= 0:
                continue
            cur = start
            while labels[cur] < 0:
                labels[cur] = start
                cur = perm[cur]
                sign = -sign
            sign = -sign
        yield tuple(labels), sign


@cache
def matching(k):
    """Signed identification of rows and columns gives k! times sigma_k."""
    result = Counter()
    terms = tuple(signed_cycles(k))
    assert len(terms) == (0, 0, 1, 2, 9, 44, 265)[k]
    for (r, u), (c, v) in product(terms, repeat=2):
        graph = canonical(tuple(sorted(zip(r, c))))
        assert graph is not None
        result[graph] += u*v
    return {g: F(w, factorial(k)) for g, w in result.items() if w}


@cache
def injective(edges):
    """Four-term inclusion-exclusion on the two pairs of external labels.

    The powers of n here count only unused external vertices. All internal
    variables occur as edge endpoints before moment reduction.
    """
    result = Counter()
    for row_merge, col_merge in product((False, True), repeat=2):
        r = int(row_merge)
        c = int(col_merge)
        shifted = tuple(sorted((0 if r and i == 1 else i,
                                0 if c and j == 1 else j) for i, j in edges))
        graph = canonical(shifted)
        if graph is None:
            continue
        free = 4-r-c-len({i for i, j in shifted if i < 2})-len({j for i, j in shifted if j < 2})
        assert free >= 0
        result[graph, free] += (-1)**(r+c)
    return tuple((g, e, v) for (g, e), v in result.items() if v)


def edge_list(data, stop):
    assert type(data) is list
    for pair in data:
        assert type(pair) is list and len(pair) == 2
        assert all(type(j) is int and 0 <= j < stop for j in pair)
    return tuple(map(tuple, data))


def subtract_block(obj, n, R, scale, block):
    """Subtract the sum of squares weighted by a monomial in X."""
    assert type(block) is dict and set(block) == {"flags", "weight", "squares"}
    W = edge_list(block["weight"], 2)
    assert type(block["flags"]) is list and type(block["squares"]) is list
    flags = [edge_list(f, 3) for f in block["flags"]]
    assert flags and len(W) + 2*max(map(len, flags)) <= 6
    rows = block["squares"]
    assert rows and all(type(v) is list and len(v) == len(flags) and
                        all(type(c) is int for c in v) for v in rows)
    columns = list(zip(*rows))
    # Each flag in a product sums its internal indices independently.
    fresh = [tuple((i+(i == 2), j+(j == 2)) for i, j in f) for f in flags]
    for take in product((False, True), repeat=len(W)):
        active = tuple(edge for edge, bit in zip(W, take) if bit)
        prefactor = R**len(active)/(n**(len(W)-len(active))*scale**2)
        terms = Counter()
        for j, col in enumerate(columns):
            for i in range(j+1):
                q = sum(a*b for a, b in zip(col, columns[i]))
                if i != j:
                    q *= 2
                if not q:
                    continue
                edges = tuple(sorted(active+flags[i]+fresh[j]))
                for g, e, count in injective(edges):
                    terms[g] += q*count*n**e
        for g, w in terms.items():
            obj[g] -= prefactor*w


def reject(value):
    raise ValueError("non-integral JSON number: "+str(value))


def as_dict(pairs):
    result = dict(pairs)
    assert len(pairs) == len(result)
    return result


def certified(n, directory=HERE):
    """Certificate lower bound for (per X - p_*) / a_n."""
    R = (F(SMALL[n-4], 1000) if n <= 11 else F(isqrt(10800**2//(n-1)), 10000))
    doc = json.loads((directory / f"outer{n}.json").read_text(),
                     parse_float=reject, parse_constant=reject, object_pairs_hook=as_dict)
    assert type(doc) is dict and set(doc) == {"n", "radius", "denominator", "blocks"}
    assert type(doc["n"]) is int and doc["n"] == n
    assert type(doc["radius"]) is list and all(type(x) is int for x in doc["radius"])
    assert doc["radius"] == [R.numerator, R.denominator]
    assert type(doc["denominator"]) is int and doc["denominator"] == 10**10
    assert type(doc["blocks"]) is list and doc["blocks"]
    obj = defaultdict(F)
    obj[()] = 1-reference(n)
    for k in range(2, min(n, 6)+1):
        for g, c in matching(k).items():
            obj[g] += A(n, k)*R**k*c
    for block in doc["blocks"]:
        subtract_block(obj, n, R, doc["denominator"], block)
    constant = obj.pop(())
    cost = sum(map(abs, obj.values()))
    bound = constant-cost-remainder(n, R**2, 7)
    assert bound > F(1, 2000), (n, bound)
    return bound


def middle(n):
    u = F(27, 25)**2/(n-1)
    known = 1+u*(A(n, 2)/2-2*A(n, 3)/(3*n)-3*A(n, 4)*u/8)
    bound = known-reference(n)-remainder(n, u, 5)
    assert bound > F(45, 10**6)
    return bound


def large():
    n = 60
    u = F(27, 25)**2/(n-1)
    low = 2*A(n, 3)/(3*n)+3*A(n, 4)*u/8
    high = F(2*(2*20**2+4*20+6), 2**20)
    # To avoid grid amplification multiply the squared bound before rounding.
    tight = sum(up((A(n, k)*S(k))**2*u**(k-2)*F(11, 4*k)**k) for k in range(5, 20))
    assert low < F(1, 50) and tight+high < F(3, 100)
    assert n*u < F(11, 10)**2 and F(11, 10)**2*F(11, 80) < F(1, 4)
    assert 3*(n-1)*100 < factorial(n+1)
    assert F(51, 100)/(1-F(51, 100*(n-1))) < F(13, 25)
    assert F(13, 25)+F(1, 1200) < F(9, 20)*(n-1)*u
    return low+tight+high


if __name__ == "__main__":
    for n in range(4, 60):
        margin = certified(n) if n < 22 else middle(n)
        assert margin > F(1, 1200*(n-1))
        print(n, "certified margin in billionths >=", (margin*10**9)//1)
    print("n >= 60, combined loss upper bound =", large())
    print("All outer comparisons verified.")

