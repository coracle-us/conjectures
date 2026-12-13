"""Independent exact replay of section 7. Requires only Python 3.9+.
Run python3 check.py (add --rows to print the full minor row selections).
Integers and Fraction throughout. No file, network, or package inputs.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd, lcm, prod
import sys

if not __debug__:
    raise RuntimeError("Run without -O so all certificate checks are active.")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def tensor(*vectors):
    return tuple(map(prod, product(*vectors)))


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def add(*terms):
    return tuple(sum(a*v[i] for a, v in terms) for i in range(len(terms[0][1])))


def permute(A, p):
    return [[A[i][j] for j in p] for i in p]


def partial(A, dims, cut):
    """Block transposes. Bit 0 selects site 0. Last index varies fastest."""
    n = prod(dims)
    assert len(A) == n and 0 <= cut < 1 << len(dims)
    for site, d in enumerate(dims):
        if cut & (1 << site):
            width = prod(dims[site+1:])
            offset = [(i // width % d)*width for i in range(n)]
            A = [[A[i-a+b][j-b+a] for j, b in enumerate(offset)]
                 for i, a in enumerate(offset)]
    return A


def primitive(v):
    ns = [int(x) for x in v]
    assert ns == list(v)
    g = gcd(*ns) or 1
    return tuple(x//g for x in ns)


def null(A):
    """Primitive integer basis, free columns in order, via rational RREF."""
    r, n = 0, len(A[0])
    R = [list(map(Q, v)) for v in A]
    pivots = []
    for j in range(n):
        p = next((i for i in range(r, len(R)) if R[i][j]), None)
        if p is None:
            continue
        R[r], R[p] = R[p], R[r]
        R[r] = [x/R[r][j] for x in R[r]]
        for i, v in enumerate(R):
            if i != r and v[j]:
                R[i] = [x-v[j]*y for x, y in zip(v, R[r])]
        pivots.append(j)
        r += 1
    result = []
    for j in range(n):
        if j not in pivots:
            v = [Q(int(k == j)) for k in range(n)]
            for i, k in enumerate(pivots):
                v[k] = -R[i][j]
            c = lcm(*(x.denominator for x in v))
            result.append(primitive([c*x for x in v]))
    assert all(dot(a, v) == 0 for a in A for v in result)
    return result


def psd_rank(A):
    """Exact positive Schur pivots, skipping identically zero rows."""
    assert all(list(x) == list(y) for x, y in zip(A, zip(*A)))
    R = [list(map(Q, row)) for row in A]
    rank = 0
    while R:
        a = R[0][0]
        assert a >= 0
        if a:
            rank += 1
            R = [[x-row[0]*b/a for x, b in zip(row[1:], R[0][1:])]
                 for row in R[1:]]
        else:
            assert not any(R[0])
            R = [row[1:] for row in R[1:]]
    return rank


def complement(vectors):
    norms = [dot(v, v) for v in vectors]
    c = lcm(*norms)
    n = len(vectors[0])
    assert all(dot(v, w) == 0 for i, v in enumerate(vectors) for w in vectors[:i])
    A = [[c*(i == j) - sum((c//s)*v[i]*v[j] for s, v in zip(norms, vectors))
          for j in range(n)] for i in range(n)]
    assert all(dot(A[i], A[j]) == c*A[i][j] for i in range(n) for j in range(n))
    assert sum(A[i][i] for i in range(n)) == c*(n-len(vectors))
    return A


def cases():
    a, b = basis(2)
    plus, minus = (1, 1), (1, -1)
    shifts = [tensor(a, b, plus), tensor(b, plus, a),
              tensor(plus, a, b), tensor(minus, minus, minus)]
    yield (2, 2, 2), complement(shifts), shifts, list(range(8))

    e = basis(8)
    terms = [(3, add((1, e[i]), (1, e[i+5]))) for i in range(3)]
    terms.extend([(3, e[3]), (1, add((2, e[4]), (1, e[7])))])
    H = [[sum(w*v[i]*v[j] for w, v in terms) for j in range(8)] for i in range(8)]
    assert sum(H[i][i] for i in range(8)) == 26
    claimed = [add((1, e[0]), (-1, e[5])), add((1, e[1]), (-1, e[6])),
               add((2, e[2]), (1, e[4]), (-2, e[7]))]
    yield (2, 4), H, claimed, [3, 2, 1, 0, 7, 6, 5, 4]
    swap = [4*i+j for j in range(4) for i in range(2)]
    yield (4, 2), permute(H, swap), [tuple(v[i] for i in swap) for v in claimed], \
        [6, 7, 4, 5, 2, 3, 0, 1]

    a, b, c = basis(3)
    u, v, w = (1, -1, 0), (0, 1, -1), (1, 1, 1)
    tiles = [tensor(a, u), tensor(u, c), tensor(c, v), tensor(v, a), tensor(w, w)]
    yield (3, 3), complement(tiles), tiles, list(range(9))


def cut_kernels(dims, A, claimed, reverse):
    """Return bases computed from the matrices and independent displayed lists."""
    n = prod(dims)
    assert len(null(claimed)) == n-len(claimed)
    result, displayed = [], []
    for cut in range(1 << len(dims)):
        B = partial(A, dims, cut)
        assert partial(B, dims, cut) == A
        p = reverse if cut in (1, 2) else list(range(n))
        assert B == permute(A, p)
        displayed.append([tuple(v[i] for i in p) for v in claimed])
        assert all(dot(row, v) == 0 for v in displayed[-1] for row in B)
        kernel = null(B)
        assert len(claimed) == len(kernel) == n-psd_rank(B)
        result.append(kernel)
    return result, displayed


def lift(kernels, d):
    return [[tensor(v, s) for s in basis(d) for v in K] for K in kernels]


def bose(dims):
    """Columns of an unnormalized real basis, order (base sites, extra copy)."""
    local = basis(dims[0])
    side = basis(prod(dims[1:]))
    cols = []
    for i, x in enumerate(local):
        for j, y in enumerate(local[i:], start=i):
            for z in side:
                v = tensor(x, z, y)
                if i != j:
                    v = add((1, v), (1, tensor(y, z, x)))
                cols.append(v)
    assert not null(list(zip(*cols)))
    return cols


def equations(dims, lifted, cols, start):
    """Apply each cut to actual symmetric dyads, then multiply by lifted kernels."""
    sparse = [[[(j, t) for j, t in enumerate(v) if t] for v in block]
              for block in lifted]
    columns = []
    for x, y in combinations_with_replacement(cols, 2):
        T = [[a*b for b in x] for a in x] if x == y else [
            [a*b+c*d for d, b in zip(x, y)] for a, c in zip(x, y)]
        image = []
        for cut in range(start, len(lifted)):
            B = partial(T, dims + (dims[0],), cut)
            for v in sparse[cut]:
                image.extend(sum(row[j]*t for j, t in v) for row in B)
        columns.append(image)
    return list(zip(*columns))


def select(A):
    """Lexicographically first independent rows, using primitive integer operations."""
    pivots, rows = {}, []
    for i, row in enumerate(A):
        for j in sorted(pivots):
            if row[j]:
                p = pivots[j]
                row = primitive([p[j]*x-row[j]*y for x, y in zip(row, p)])
        if any(row):
            j = next(j for j, x in enumerate(row) if x)
            pivots[j] = row
            rows.append(i)
        if len(pivots) == len(row):
            break
    return rows


def bareiss(A):
    """Integer determinant of the original selected minor, with row pivoting."""
    n = len(A)
    assert n and all(len(v) == n for v in A)
    R = [list(v) for v in A]
    sign, prev = 1, 1
    for j in range(n-1):
        if not R[j][j]:
            i = next(i for i in range(j+1, n) if R[i][j])
            R[i], R[j] = R[j], R[i]
            sign = -sign
        pivot = R[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                q, r = divmod(pivot*R[i][k]-R[i][j]*R[j][k], prev)
                assert r == 0
                R[i][k] = q
            R[i][j] = 0
        prev = pivot
    return sign*R[-1][-1]


def certify(A, name, expected):
    rows = select(A)
    assert len(rows) == len(A[0]) == expected
    d = bareiss([A[i] for i in rows])
    assert d % 101 != 0
    print(f"  {name}: {len(A)} x {len(rows)}, det = {d}, mod 101 = {d % 101}")
    if name == "reduced" or "--rows" in sys.argv:
        print("    zero-based rows:", *rows)


def run():
    targets = {(2, 2, 2): (12, 78, 4), (2, 4): (12, 78, 6),
               (4, 2): (20, 210, 8), (3, 3): (18, 171, 3)}
    for dims, A, claimed, reverse in cases():
        kernels, displayed = cut_kernels(dims, A, claimed, reverse)
        lifted = lift(kernels, dims[0])
        U = bose(dims)
        # A column in span(U) belongs to the allowed support iff its coordinates
        # are in the right kernel of the lifted, untransposed constraints.
        Z = null([[dot(v, u) for u in U] for v in lifted[0]])
        W = [tuple(dot(z, row) for row in zip(*U)) for z in Z]
        assert all(dot(w, v) == 0 for w in W for v in lifted[0])
        assert not null(list(zip(*W)))
        h, n, m = targets[dims]
        assert len(U) == h and len(W) == m
        print(f"{dims}: {len(kernels)} cuts, kernel dimensions {[len(K) for K in kernels]}")
        print(f"  Bose dimension {h}, allowed support dimension {m}")
        certify(equations(dims, lifted, U, 0), 'full', n)
        certify(equations(dims, lift(displayed, dims[0]), U, 0), 'listed', n)
        certify(equations(dims, lifted, W, 1), 'reduced', m*(m+1)//2)


if __name__ == '__main__':
    run()
