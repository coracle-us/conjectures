"""Independent exact verifier for the inner permanent inequality. Python >=3.10.

No input files.  Use python3 -B verify_inner.py.  The Gram operator is
applied twice via the subset lattice.  See REPORT.md for the derivation.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, isqrt


def check(test):
    if not test:
        raise ArithmeticError("certificate check failed")


def root(x):
    """Least multiple of 10^-12 above or equal to the square root."""
    scale = 10**12
    y = x * scale**2
    i = isqrt(y.numerator // y.denominator)
    return F(i + (i*i < y), scale)


def der(j):
    d = 1
    for k in range(1, j+1):
        d = k*d + (-1)**k
    return d


def center(n):
    """Return D, t and a function evaluating minors of D X_*."""
    m = n-1
    T, A, B = (m-1)*der(m-1), der(m), der(m)+der(m-1)
    D = T+m*A

    @cache
    def minor(q, f, row, col):
        # q remaining rows and columns, f forbidden matches.  row, col
        # give the presence of the special row and column in the minor.
        check(0 <= f <= q-max(row, col))
        if f:
            return minor(q, f-1, row, col) - B*minor(q-1, f-1, row, col)
        if not q:
            return 1
        if row and col:
            if q == 1:
                return T
            return T*minor(q-1, 0, 0, 0) + (q-1)*A*minor(q-1, 0, 0, 1)
        return q*(A if row or col else B)*minor(q-1, 0, 0, 0)

    check(T <= A <= B and A+(m-1)*B == D)
    c = minor(m, m, 0, 0)
    check(c == minor(m, m-1, 0, 1) == minor(m, m-2, 1, 1) == B**m*der(m))
    check(D*c == minor(n, m, 1, 1) and F(c, D**m) < F(der(n), m**n))
    return D, F(T, D), minor


def states(total, inside, size):
    # First three labels are distinguished. 'inside' ordinary labels
    # belong to the fixed left set. r counts these in the right set.
    for mask in range(8):
        count = size-mask.bit_count()
        for r in range(max(0, count-total+inside), min(inside, count)+1):
            yield mask, r


def distinguished(n, h, minor):
    # Integer distinguished-entry array for V_12. A mask bit is a label.
    table = {}
    for i in range(8):
        inside = h-i.bit_count()
        if not 0 <= inside <= n-3:
            continue
        for j, r in states(n-3, inside, h):
            c = 0
            for a, b, sign in ((1, 1, 1), (2, 4, 1), (2, 1, -1), (1, 4, -1)):
                if not (a & i or b & j):
                    left, right = i | a, j | b
                    f = n-3-2*h+i.bit_count()+j.bit_count()+r
                    f += (6 & ~(left | right)).bit_count()
                    c += sign * minor(n-h-1, f, 1-(left & 1), 1-(right & 1))
            table[i, j, r] = c
    return table


def gram(n, h, table):
    """Right multiply by n^h G, with one subset transform in each direction."""
    output = {}
    for i in range(8):
        inside = h-i.bit_count()
        outside = n-3-inside
        if min(inside, outside) < 0:
            continue
        layers = [dict() for _ in range(h+1)]
        for j, r in states(n-3, inside, h):
            layers[h][j, r] = table[i, j, r]
        for t in reversed(range(h)):
            nxt = layers[t+1]
            for j, r in states(n-3, inside, t):
                s = t-j.bit_count()-r
                value = sum(nxt[j | b, r] for b in (1, 2, 4) if not j & b)
                value += (inside-r)*nxt.get((j, r+1), 0)
                value += (outside-s)*nxt.get((j, r), 0)
                layers[t][j, r], remainder = divmod(value, h-t)
                check(remainder == 0)
        prev = {}
        for t, layer in enumerate(layers):
            cur = {}
            for (j, r), val in layer.items():
                s = t-j.bit_count()-r
                value = (-1)**(h-t)*n**t*val
                value += sum(prev[j ^ b, r] for b in (1, 2, 4) if j & b)
                value += r*prev.get((j, r-1), 0) + s*prev.get((j, r), 0)
                cur[j, r] = value
            prev = cur
        for (j, r), val in prev.items():
            output[i, j, r] = val
    return output


def transpose(table):
    return {(j, i, r): v for (i, j, r), v in table.items()}


def orbits(n, h, table):
    """Pair the raw array with G C G. Include every edge class in one pass."""
    d = min(5, n)  # distinguish the union of all representative endpoints and 0
    edges = [(1, 2), (2, 1), (1, 3), (2, 3), (3, 4)][:d]
    if h == 1:  # quadratic form, pair directly with a second edge
        def entry(a, b):
            return table[1 << a if a < 3 else 0, 1 << b if b < 3 else 0, 0]
        return [entry(0, 0) + entry(a, b) - entry(a, 0) - entry(0, b)
                for a, b in edges]

    both = transpose(gram(n, h, transpose(gram(n, h, table))))
    rest = n-d
    labels = {}
    for i in range(1 << d):
        if 0 <= h-i.bit_count() <= rest:
            labels[i] = [(i & 1) + 2*((i >> a) & 1) + 4*((i >> b) & 1)
                         for a, b in edges]
    dot = [0]*d
    mass = 0
    for i, left in labels.items():
        for j, right in labels.items():
            u, v = h-i.bit_count(), h-j.bit_count()
            for r in range(max(0, u+v-rest), min(u, v)+1):
                count = comb(rest, u)*comb(u, r)*comb(rest-u, v-r)
                mass += count
                shared = r + (i & j).bit_count()
                def key(a, b):
                    return a, b, shared-(a & b).bit_count()
                weight = count*both[key(left[0], right[0])]
                for p, (a, b) in enumerate(zip(left, right)):
                    dot[p] += weight*table[key(a, b)]
    check(mass == comb(n, h)**2)
    return dot


def dense(n, h, entries):
    """Small orders only. Check every ordered edge without compressing sets."""
    m = n-1
    def count(s):
        return sum(all(i != j for i, j in enumerate(p)) for p in permutations(range(s)))
    a, prev = count(m), count(m-1)
    X = [[(m-1)*prev]+[a]*m]
    X += [[a]+[(a+prev)*(i != j) for j in range(m)] for i in range(m)]
    Q = [[n*(i == j)-1 for j in range(n)] for i in range(n)]

    @cache
    def per(gram_matrix, rows, cols):
        if not rows:
            return 1
        matrix = Q if gram_matrix else X
        return sum(matrix[rows[0]][j]*per(gram_matrix, rows[1:], cols[:t]+cols[t+1:])
                   for t, j in enumerate(cols))

    subsets = list(combinations(range(n), h))
    remaining = [{r: tuple(i for i in range(n) if i != r and i not in S)
                  for r in range(n) if r not in S} for S in subsets]
    def array(a, b):
        terms = ((0, 0, 1), (a, b, 1), (a, 0, -1), (0, b, -1))
        def get(I, J):
            return sum(sign*per(False, I[i], J[j])
                       for i, j, sign in terms if i in I and j in J)
        return [[get(I, J) for J in remaining] for I in remaining]

    mat = array(1, 2)
    if h > 1:
        G = [[per(True, I, J) for J in subsets] for I in subsets]
        def multiply(U, V):
            cols = list(zip(*V))
            return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in U]
        mat = multiply(G, multiply(mat, G))
    for a, b in permutations(range(1, n), 2):
        if h == 1:
            val = mat[0][0]+mat[a][b]-mat[a][0]-mat[0][b]
        else:
            val = sum(x*y for u, v in zip(mat, array(a, b)) for x, y in zip(u, v))
        orbit = (0 if (a, b) == (1, 2) else 1 if (a, b) == (2, 1)
                 else 2 if a == 1 or b == 2 else 3 if a == 2 or b == 1 else 4)
        check(val == entries[orbit])
    per.cache_clear()


def spectrum(m, entries, scale):
    # Action on the (1,2) coefficient of each invariant summand, divided
    # by the corresponding action of the Frobenius form in the edge basis.
    a, b, c, d, e = (entries + [0])[:5]
    out = [
        F(a+b+2*(m-2)*(c+d)+(m-2)*(m-3)*e, m*m+m-1),
        F(a+b+(m-4)*(c+d)-2*(m-3)*e, m-1),
        F(a-b+(m-2)*(c-d), m+1),
        a-b-2*(c-d),
    ]
    if m > 3:
        out.append(a+b-2*(c+d)+2*e)
    check(min(out) >= 0)
    return [scale*x for x in out]


def finite(n):
    D, t, minor = center(n)
    m = n-1
    coeff = {}
    for k in range(2, n+1):
        h = k-1
        raw = distinguished(n, h, minor)
        values = orbits(n, h, raw)
        if n <= 8:
            dense(n, h, values)
        factor = F(n**n, k*factorial(n)*D**(n-k))
        if k == 2:
            quad = spectrum(m, values, factor)
        else:
            coeff[k] = max(spectrum(m, values, (factor/n**h)**2))

    g = min(quad)
    t0 = F(m-1, m*m+m-1)
    q = (1-t0)/m
    d2 = (t-t0)**2/(m*t0)
    radii = (543, 510, 480, 450, 430, 410, 400, 390)
    R2 = F(radii[n-4], 1000)**2 if n < 12 else F(27, 25)**2/m

    def gain(radius2):
        check(radius2 > q+d2)
        S = root(radius2-q)+root(d2)
        def loss(s):
            return sum(root(c)*s**(k-2) for k, c in coeff.items())
        if n != 4:
            return g-loss(S)
        check((g, quad[0], coeff[3], coeff[4]) == (F(11,24), F(8,11), F(272,81), F(25,9)))
        check((q, d2, q+d2) == (F(3,11), F(3,352), F(9,32)) and S < F(121,500))
        s0 = F(1, 5)
        num = s0*s0+q+d2-radius2
        cosine2 = num**2/(4*d2*s0*s0)
        check(num > 0 and cosine2 > F(49,100))
        check(g+(quad[0]-g)*F(49,100) > F(59,100))
        check(loss(s0) < F(434,1000) and loss(S) < F(55,100))
        return min(g-loss(s0), g+(quad[0]-g)*cosine2-loss(S))

    actual2 = F(isqrt(10800**2 // m), 10000)**2 if n >= 12 else R2
    check(actual2 <= R2)
    low, actual = gain(R2), gain(actual2)
    check(F(1, 50) < low <= actual)
    return low, actual


def infinite():
    A, v, z = F(21, 20), F(9, 40), F(47, 100)
    eps = F(1, 10000)
    check(2 < eps*der(19) and (1+F(1,399))**2 < 20*v*v)
    check(F(27,25)**2-1+F(1,20) < (z-eps)**2)
    check(F(isqrt(10800**2 // 20), 10000)**2 <= F(27,25)**2/20)
    x = v+z
    u = v*x
    w = F(7, 22)
    check(0 < u < 1 and A*x*x*(F(1,2)+2*u/3+3*u*u/4+u**3/(1-u)) < w)
    check(1+w+w*w/(2*(1-w/3)) == F(3569,2596) < F(11,8))
    L = (F(3,8)-A*x*x/2-2*A*v*(v**3+3*z*v**2)/3)/z**2
    check(L == F(13872039,28275200) < F(99,200))
    L -= A**2*(v**4+4*z*v**3)/(8*z**2)
    check(L == F(4303705611,9048064000) < F(12,25))
    return F(1,2)-L


if __name__ == "__main__":
    print("Floored lower bounds in millionths")
    print(" n    unified    actual")
    for n in range(4, 21):
        a, b = finite(n)
        print(f"{n:2} {a*10**6//1:10} {b*10**6//1:9}", flush=True)
    print("n>=21", infinite()*10**6//1)
    print("PASS: all gains above 1/50")
