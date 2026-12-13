#!/usr/bin/env python3
"""Independent exact checks for the accompanying paper. Run with python3 check.py.

See the paper for the proofs and README.md for the scope of the finite checks.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions are required. Run without -O.")

SNAPSHOT = "49d763563508486eb952e0ff17ff7c34e766dc11ad3d6fb0df0b3f80a19a8a95"
SIGNS = (-1, 1)
WORDS = ("XXI", "ZIX", "IZZ", "ZXZ", "XZX")


class Poly:
    """Sparse polynomial over Z. Each letter is one commuting variable."""
    def __init__(self, value):
        if isinstance(value, dict):
            self.d = {k: v for k, v in value.items() if v}
        elif isinstance(value, Poly):
            self.d = value.d
        elif isinstance(value, str):
            self.d = {value: 1}
        else:
            assert type(value) is int
            self.d = {"": value} if value else {}

    def __add__(self, other):
        terms = self.d.copy()
        for k, v in Poly(other).d.items():
            terms[k] = terms.get(k, 0) + v
        return Poly(terms)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.d.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        terms = Counter()
        for k, u in self.d.items():
            for j, v in Poly(other).d.items():
                terms["".join(sorted(k + j))] += u * v
        return Poly(dict(terms))

    __rmul__ = __mul__

    def __pow__(self, n):
        assert type(n) is int and n >= 0
        return prod([self] * n, start=Poly(1))

    def __eq__(self, other):
        return self.d == Poly(other).d


def hermitian_det(a, b, c, d):
    """Leibniz expansion for row 1 = (1,a,b), entry 23 = c+id, diagonal 1."""
    mat = (((1, 0), (a, 0), (b, 0)),
           ((a, 0), (1, 0), (c, d)),
           ((b, 0), (c, -d), (1, 0)))
    re = im = 0
    for perm in permutations(range(3)):
        inv = sum(perm[i] > perm[j] for i, j in combinations(range(3), 2))
        x, y = (-1)**inv, 0
        for i, j in enumerate(perm):
            m, n = mat[i][j]
            x, y = x*m - y*n, x*n + y*m
        re += x
        im += y
    assert im == 0
    return re


def symbolic():
    # Squared local sine coordinates x,y,z.
    x, y, z = map(Poly, "xyz")
    squared = (x*y, (1-x)*z, (1-y)*(1-z), (1-x)*y*(1-z), x*(1-y)*z)
    assert sum(squared) == 1 and prod(squared[:3]) == prod(squared[3:])

    # For the inverse, a,b,c,u,v stand for A²,B²,C²,U²,V².
    a, b, c, u = map(Poly, "abcu")
    v = 1-a-b-c-u
    sx, cx, sy, cy, sz, cz = a+v, b+u, a+u, c+v, b+v, c+u
    assert (sx+cx, sy+cy, sz+cz) == (1-c, 1-b, 1-a)
    equations = (sx*sy - a*(1-c)*(1-b), cx*sz - b*(1-c)*(1-a),
                 cy*cz - c*(1-b)*(1-a), cx*sy*cz - u*(1-c)*(1-b)*(1-a),
                 sx*cy*sz - v*(1-c)*(1-b)*(1-a))
    # Polynomial long division by u²-(1-a-b-c)u+abc.
    for residual in equations:
        while any(k.count("u") >= 2 for k in residual.d):
            k = max(residual.d, key=lambda m: m.count("u"))
            factor = Poly({k.replace("u", "", 2): residual.d[k]})
            residual -= factor * (a*b*c-u*v)
        assert residual == 0

    A, B, C, U, V = map(Poly, "ABCUV")
    norm = A*A+B*B+C*C+U*U+V*V
    pair = []
    for s in SIGNS:
        d = U+s*V
        F = hermitian_det(A, B, s*C, d)
        assert F == 1-norm-2*s*(U*V-A*B*C)
        assert F == (1-A*A)*(1-B*B) - (s*C-A*B)**2 - d*d
        assert F == (1-A*A)*(1-C*C) - (B-s*A*C)**2 - d*d
        pair.append(F)
    assert sum(pair) == 2*(1-norm)
    product_det = prod(pair)
    assert max(map(len, product_det.d)) == 6 and product_det.d["AABBCC"] == -4

    # Gram reduction for the unequal profile, and global vs local attenuation.
    assert hermitian_det(2*a-1, 2*b-1, 2*c-1, 0) == 4*(4*a*b*c-(1-a-b-c)**2)
    p, q, h, t, s, w = map(Poly, "pqhtsw")
    four_pqh_H = 2*p*q*h*(p+q+h) - (p*q)**2 - (p*h)**2 - (q*h)**2
    assert 4*p*p*q*h-four_pqh_H == (p*q+p*h-q*h)**2
    gram_norm = ((q*h)**2+(p*h)**2+(p*q)**2
                 + 2*p*q*h*(p*(2*a-1)+q*(2*b-1)+h*(2*c-1)))
    assert four_pqh_H + gram_norm == 4*p*q*h*(p*a+q*b+h*c)
    assert 4*t*t+s*t*t*(1+t)-4 == (1+t)*(s*t*t+4*t-4)
    # w = 1-S-s/4 = (e-f)². No upper bound is used for t<1/3.
    equal = (1-w)*4*t*t-s*t*t+(4*w+3*s)*t**3
    assert 3*t*t*(1+t)-equal == (1-s)*t*t*(3*t-1)+4*w*t*t*(1-t)
    print("PASS symbolic | norm, 5 inverse identities, 2 Hermitian determinants,"
          " degree 6, Gram and noise identities")


I = ((1, 0), (0, 1))
X = ((0, 1), (1, 0))
Z = ((1, 0), (0, -1))
PAULI = {"I": I, "X": X, "Z": Z}


def kron(*mats):
    out = ((1,),)
    for mat in mats:
        out = tuple(tuple(x*y for x in row for y in line) for row in out for line in mat)
    return out


def multiply(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def linear(*terms):
    n = len(terms[0][1])
    return tuple(tuple(sum(k*m[i][j] for k, m in terms) for j in range(n)) for i in range(n))


def column_projector(x):
    assert sum(t*t for t in x) == 1
    return tuple(tuple(t*u for t in x) for u in x)


def gauss_rank(a):
    rows = [list(map(Q, row)) for row in a]
    k = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        for i in range(k+1, len(rows)):
            factor = rows[i][j] / rows[k][j]
            rows[i] = [s-factor*t for s, t in zip(rows[i], rows[k])]
        k += 1
    return k


def string_matrices(frames):
    return tuple(kron(*(site[axis] for site, axis in zip(frames, word))) for word in WORDS)


I8 = kron(I, I, I)
P = string_matrices((PAULI,)*3)


def pauli_checks():
    for m in P:
        assert multiply(m, m) == I8 and sum(m[i][i] for i in range(8)) == 0
        for mask in range(8):
            for i, j in product(range(8), repeat=2):
                d = mask & (i ^ j)
                assert m[i][j] == m[i ^ d][j ^ d]
    for m, n in combinations(P, 2):
        assert multiply(m, n) == linear((-1, multiply(n, m)))

    # Enumerate all real Pauli products, including the six local signs separately.
    def factors(signs):
        sx, cx, sy, cy, sz, cz = signs
        return sx*sy, cx*sz, cy*cz, cx*sy*cz, sx*cy*sz

    all_signs = list(product(SIGNS, repeat=6))
    outputs = Counter(factors(t) for t in all_signs)
    assert outputs == Counter({k: 4 for k in product(SIGNS, repeat=5) if prod(k) == 1})
    group = [t for t in all_signs if factors(t) == (1,)*5]
    assert set(group) == {(a, b, a, a*b, b, a*b) for a, b in product(SIGNS, repeat=2)}
    fixed = set()
    for word in product("IXZ", repeat=3):
        average = sum(prod(1 if axis == "I" else t[2*j+(axis == "Z")]
                           for j, axis in enumerate(word)) for t in group)
        assert average in (0, 4)
        if average:
            fixed.add("".join(word))
    assert fixed == {"III", *WORDS}
    # Each support of nonzero outputs smaller than 5 has every projected sign pattern.
    for mask in product((False, True), repeat=5):
        if not all(mask):
            assert len({tuple(t for t, b in zip(row, mask) if b) for row in outputs}) == 2**sum(mask)

    # Direct matrix checks include zero local components, all six signed pair axes
    # and the four signed triple axes. Input vectors are real unit spinors.
    samples = ((1, 0), (0, 1), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(-12, 13)))
    rotations = {(1, 1): I, (-1, 1): Z, (1, -1): X, (-1, -1): multiply(X, Z)}
    orbit_matrices = {}
    for spinors in product(samples, repeat=3):
        expectations = tuple(t for x, y in spinors for t in (2*x*y, x*x-y*y))
        m = factors(expectations)
        projectors = []
        for signs in group:
            states = []
            for i, v in enumerate(spinors):
                r = rotations[signs[2*i:2*i+2]]
                states.append(column_projector(tuple(sum(x*y for x, y in zip(row, v)) for row in r)))
            projectors.append(kron(*states))
        lhs = linear(*((2, state) for state in projectors))
        assert lhs == linear((1, I8), *zip(m, P)) and gauss_rank(lhs) == 4
        orbit_matrices[m] = lhs
    mixtures = 0
    for m, n in combinations(orbit_matrices, 2):
        if m[0] == n[0] and m[2] == n[2]:
            point = tuple((Q(a)+2*b)/3 for a,b in zip(m,n))
            assert sum(a*a for a in point) < 1
            eight = linear((Q(1,3), orbit_matrices[m]), (Q(2,3), orbit_matrices[n]))
            assert eight == linear((1,I8), *zip(point,P)) and gauss_rank(eight) == 8
            mixtures += 1
    assert mixtures
    # Rotate the two maximal triple axes to the known GHZ-diagonal example.
    # Expand (X-Y)(X+Y)(X+Y) + (X+Y)(X-Y)(X-Y) in the Pauli basis.
    expansion = {}
    for word in product("XY", repeat=3):
        coeff = (-1)**(word[0]=="Y") + (-1)**word[1:].count("Y")
        if coeff:
            expansion["".join(word)] = coeff
    assert expansion == {"XXX": 2, "XYY": 2, "YXY": -2, "YYX": -2}
    for j, sign in product(range(5), SIGNS):
        axis = tuple(sign*int(i == j) for i in range(5))
        assert gauss_rank(linear((1, I8), *zip(axis, P))) == 4
        assert gauss_rank(linear((1, I8), *zip([Q(t, 2) for t in axis], P))) == 8
        # Every axis can be obtained with X or Z eigenvectors, in Bloch coordinates.
        assert any(factors(t) == axis for t in product((0, 1, -1), repeat=6)
                   if all(t[k]**2+t[k+1]**2 == 1 for k in (0, 2, 4)))
    print(f"PASS Pauli | 10 anticommutators, 40 partial transposes, 27 strings,"
          f" 64 sign assignments, {len(samples)**3} product orbits, 10 signed axes,"
          f" {mixtures} rank-8 mixtures, GHZ expansion")


def chord(point):
    """Check an independent stronger direction, holding the first and third coordinates."""
    A, t, C, U, V = point
    a, s, u, v = A*C, (1-A*A)*(1-C*C), U+V, U-V
    f, g = s-(t-a)**2-u*u, s-(t+a)**2-v*v
    assert f >= 0 and g >= 0
    if f*g == 0:
        # Vary the free rectangle coordinate. If both vanish no variation is needed.
        assert s >= (t-a)**2 and s >= (t+a)**2
        return "corner" if f == g else "edge"
    if f < g:
        f, g, a, u, v = g, f, -a, v, u
    R = f / g
    if R == 1:
        T, L, W = ((u-v)/(2*a), Q(1), Q(1)) if a else (Q(1), Q(0), Q(0))
        assert 2*a*T-u*L+v*W == 0 and T*T+L*L == T*T+W*W > 0
        return "R=1,offset" if a else "R=1,centered"

    # Use (dt,du,dv) = (T0+T1*z,1,W0+W1*z), z² = z2 > 0.
    # Check the two coefficients of F+(x+lambda*d)-R*F-(x+lambda*d)
    # separately in Q[z]/(z²-z2), valid for both real choices of z.
    X, Y = (R-1)*t+(R+1)*a, R*v
    S = X*X/(R-1)+Y*Y/R
    assert S-u*u == (R-1)*s + 4*R*a*a/(R-1) > 0
    z2 = (S-u*u)/(R*(R-1))
    T0, T1 = u*X/((R-1)*S), -Y/S
    W0, W1 = u*Y/(R*S), X/S
    assert X*T0+Y*W0 == u and X*T1+Y*W1 == 0
    assert (R-1)*(T0*T0+z2*T1*T1)+R*(W0*W0+z2*W1*W1) == 1
    assert (R-1)*T0*T1 + R*W0*W1 == 0
    # F+ is strictly concave on this line with F+(0)>0, since du=1.
    # The draft's original inertia splitting may have a singular AB block.
    return "R>1,singular" if (R-1)**2 == C*C*(R+1)**2 else "R>1,ordinary"


def in_ball_checks():
    counts = Counter()
    tried = 0
    for n in (2, 3):
        for a, b, c, u, v in product(range(-n, n+1), repeat=5):
            tried += 1
            norm = a*a+b*b+c*c+u*u+v*v
            d = n*u*v-a*b*c
            det = [n**3-n*(a*a+b*b+c*c+(u+s*v)**2)+2*s*a*b*c for s in SIGNS]
            minors = [n*n-a*a, n*n-b*b, *(n*n-c*c-(u+s*v)**2 for s in SIGNS)]
            assert sum(det) == 2*n*(n*n-norm)
            assert (min(det) >= 0) == (min(det+minors) >= 0) == (n*norm+2*abs(d) <= n**3)
            if min(det) < 0:
                counts["outside" if norm > n*n else "PPT entangled"] += 1
                continue
            counts[chord(tuple(Q(x, n) for x in (a, b, c, u, v)))] += 1
    assert len(counts) == 8 and counts["R>1,singular"] > 0
    print(f"PASS scaled lattice | {tried} evaluations, " + ", ".join(
        f"{k} {counts[k]}" for k in sorted(counts)))

    # Opposite boundary pieces require opposite determinant signs.
    for sign in SIGNS:
        U, V = Q(3, 5), Q(3*sign, 5)
        assert U*U+V*V < 1
        values = {s: hermitian_det(0, 0, 0, U+s*V) for s in SIGNS}
        assert values == {sign: Q(-11, 25), -sign: 1}
    assert hermitian_det(2, 2, 2, 0) == 5 and 1-2**2 < 0
    # Positive ABC cancels UV. Changing their relative sign rejects a boundary state.
    A, U = Q(1, 2), Q(1, 3)
    assert 3*A*A+2*U*U+2*abs(U*U-A**3) == 1
    assert 3*A*A+2*U*U+2*abs(U*U+A**3) > 1
    # At A=B=C=0 the rectangle is [-1,1]^2. The target (u,v)=(1/2,0)
    # cannot be reached by 2 corners. Checking even the lines suffices.
    for (x, y), (z, w) in combinations(product(SIGNS, repeat=2), 2):
        assert (Q(1, 2)-x)*(w-y) != (-y)*(z-x)
    print("PASS controls | either determinant alone fails, cubic sign matters,"
          " fixing all three pair coordinates can fail")


def simplex(dim, degree):
    if dim == 0:
        yield ()
    else:
        for head in range(degree+1):
            for tail in simplex(dim-1, degree-head):
                yield (head, *tail)


def degree_certificate():
    """No nonzero polynomial of degree <=5 vanishes on this finite boundary set.

    Work in (A,B,C,u,v) scaled by n. At each base tuple the magnitudes of
    u,v are prescribed by their squares, one fixed by a boundary equation.
    Take all four sign choices. Fourier separation in the signs divides the
    evaluation system into four rational blocks indexed by exponent parity.
    A full column rank minor modulo 1009 certifies full rank over Q and R.
    """
    prime, n = 1009, 32
    assert all(prime % i for i in range(2, 32))
    bases = []
    for a, b, c, free in simplex(4, 7):
        free += 1
        for sign in SIGNS:
            fixed_num = n**3-n*(a*a+b*b+c*c)+2*sign*a*b*c
            other_num = n**3-n*(a*a+b*b+c*c+free*free)-2*sign*a*b*c
            assert fixed_num > 0 and other_num > 0
            fixed_sq = fixed_num*pow(n, -1, prime) % prime
            squares = (fixed_sq, free*free) if sign == 1 else (free*free, fixed_sq)
            bases.append((a, b, c, *squares))
    ranks = []
    for parity in product((0, 1), repeat=2):
        basis = [(i,j,k,l//2,m//2) for i,j,k,l,m in simplex(5, 5) if (l%2, m%2) == parity]
        pivots = {}
        for a,b,c,r,s in bases:
            row = [(a**i*b**j*c**k*r**l*s**m) % prime for i,j,k,l,m in basis]
            for i in range(len(row)):
                if not row[i]:
                    continue
                if i not in pivots:
                    inv = pow(row[i], -1, prime)
                    pivots[i] = [x*inv % prime for x in row[i:]]
                    break
                k = row[i]
                row[i:] = [(x-k*y) % prime for x, y in zip(row[i:], pivots[i])]
            if len(pivots) == len(basis):
                break
        assert len(pivots) == len(basis)
        ranks.append(len(pivots))
    assert sum(ranks) == comb(10, 5)
    print(f"PASS pencil lower bound | boundary pool {len(bases)*4} points,"
          f" ranks mod {prime} {ranks}, total {sum(ranks)}/252")


def complement(spinors):
    """Bravyi products in the original computational basis, no Pauli assumptions."""
    one, zero = (0, 1), (1, 0)
    a,b,c = spinors
    def orth(v):
        return (-v[1], v[0])
    words = ((zero, zero, zero), (one,b,c), (a,one,orth(c)), (orth(a),orth(b),one))
    products = [kron(*(column_projector(x) for x in trip)) for trip in words]
    Pi = linear(*((1, m) for m in products))
    assert multiply(Pi, Pi) == Pi and gauss_rank(Pi) == 4
    return linear((Q(1, 4), I8), (Q(-1, 4), Pi))


def depolarize(rho, r, bit):
    """Literal partial trace followed by reinserting the maximally mixed qubit."""
    def entry(i,j):
        reduced = 0 if (i^j)&bit else rho[i&~bit][j&~bit]+rho[i|bit][j|bit]
        return r*rho[i][j]+(1-r)*Q(reduced, 2)
    return tuple(tuple(entry(i,j) for j in range(8)) for i in range(8))


def raw_channel_checks():
    examples = ((Q(3, 5), Q(4, 5)), (Q(12, 13), Q(5, 13)), (Q(8, 17), Q(15, 17)))
    rates = ((1, 1, 1), (0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 0, 0),
             (Q(3, 4), 1, 1), (Q(4, 5),)*3, (Q(1, 3), Q(2, 5), Q(5, 7)))
    count = 0
    for spinors in (*permutations(examples), (examples[0],)*3):
        frames = [{"I": I, "X": linear((c, X), (-s, Z)), "Z": linear((s, X), (c, Z))}
                  for c,s in spinors]
        operators = string_matrices(frames)
        (c1,s1),(c2,s2),(c3,s3) = spinors
        a,b,c = s1*s2, c1*s3, c2*c3
        e,f = c1*s2*c3, s1*c2*s3
        assert a*b*c == e*f == s1*c1*s2*c2*s3*c3
        rho = complement(spinors)
        for retention in rates:
            noisy = rho
            for r, bit in zip(retention, (4, 2, 1)):
                noisy = depolarize(noisy, r, bit)
            coeff = tuple(sum(noisy[i][j]*op[j][i] for i,j in product(range(8), repeat=2))
                          for op in operators)
            assert linear((8, noisy)) == linear((1, I8), *zip(coeff, operators))
            x,y,z = retention
            assert coeff == (-x*y*a, x*z*b, -y*z*c, x*y*z*e, -x*y*z*f)
            A,B,C,U,V = coeff
            score = (x*y*a)**2+(x*z*b)**2+(y*z*c)**2+(x*y*z)**2*(e*e+f*f+4*e*f)
            assert min(hermitian_det(A,B,s*C,U+s*V) for s in SIGNS) == 1-score
            if x == y == z:
                S = a*a+b*b+c*c
                assert score == S*x**4+(1-S+4*e*f)*x**6
            count += 1
    print(f"PASS channels | {count} direct 8x8 complement/depolarization/reconstruction checks")


def parameters(x):
    a,b,c = x
    return (a*b, a*c, b*c), prod(x)


def optimum(x):
    """Manuscript formula. Return case as well as value, testing strict triangle signs."""
    weights, D = parameters(x)
    p,q,h = (3*D-t for t in weights)
    if min(p,q,h) <= 0:
        return ("zero" if min(p,q,h) == 0 else "negative"), max(weights)
    sides = tuple(1/t for t in (p,q,h))
    excess = 2*max(sides)-sum(sides)
    if excess >= 0:
        return ("degenerate" if excess == 0 else "long"), max(weights)
    return "triangle", 3*D-(p+q+h)/2+(p*q/h+p*h/q+q*h/p)/4


def profile_checks():
    """Evaluate Gram bound, recover actual optimal angles, and compare sampled UPBs."""
    cases = Counter()
    domain = tuple(Q(k, n) for k,n in ((0,1), (1,5), (1,3), (7,20), (2,5),
                                        (1,2), (9,16), (2,3), (4,5), (1,1)))
    # Sample squares with rational sin(theta)*cos(theta), including Shifts.
    sample_angles = ((Q(1,2), Q(1,2)), (Q(9,25), Q(12,25)),
                     (Q(16,25), Q(12,25)), (Q(25,169), Q(60,169)))
    probes = []
    for trip in product(sample_angles, repeat=3):
        i,j,k = (z[0] for z in trip)
        ef = prod(z[1] for z in trip)
        squares = i*j, (1-i)*k, (1-j)*(1-k)
        e2,f2 = (1-i)*j*(1-k), i*(1-j)*k
        assert sum(squares)+e2+f2 == 1 and prod(squares) == e2*f2 == ef*ef
        assert sum(squares)+2*ef <= 1
        probes.append((*squares,e2+f2+4*ef))
    for x in product(domain, repeat=3):
        w,D = parameters(x)
        case, bound = optimum(x)
        cases[case] += 1
        cost = tuple(3*D-t for t in w)
        assert max(w) <= bound
        if min(cost) > 0:
            # Gram square certificate for the lower bound, gap positive off triangle.
            lengths = tuple(1/t for t in cost)
            gap = max(Q(0), 2*max(lengths)-sum(lengths))
            gram_min = (2*sum(cost)+prod(cost)*(gap*gap-sum(t*t for t in lengths)))/4
            assert bound == 3*D-gram_min
            if case == "triangle":
                # Construct extremal squared a,b,c from closed oriented triangle sides.
                squares = []
                for i in range(3):
                    l,m,n = lengths[i:]+lengths[:i]
                    squares.append((l*l-(m-n)**2)/(4*m*n))
                a,b,c = squares
                r = (1-a-b-c)/2
                assert min(a,b,c,r) > 0 and a*b*c == r*r
                # Directly reconstruct the three squared sines and verify the UPB score.
                i,j,k = (a+r)/(1-c), (a+r)/(1-b), (b+r)/(1-a)
                assert 0 < min(i,j,k) and max(i,j,k) < 1
                assert (i*j,(1-i)*k,(1-j)*(1-k)) == (a,b,c)
                assert (1-i)*j*(1-k) == i*(1-j)*k == r
                assert w[0]*a+w[1]*b+w[2]*c+6*D*r == bound > max(w)
        else:
            assert bound == max(w)
        # Independent finite probe against scores from raw triples of angles.
        for a,b,c,d in probes:
            assert w[0]*a+w[1]*b+w[2]*c+D*d <= bound
    assert len(cases) == 5
    print(f"PASS unequal profile | {len(domain)**3} squared-retention triples, "
          + ", ".join(f"{k} {cases[k]}" for k in sorted(cases))
          + f", {len(probes)*len(domain)**3} direct UPB comparisons")

    def shifts_poly(t):
        return 3*t*t*(1+t)-4
    assert shifts_poly(Q(5,6)) < 0 < shifts_poly(Q(6,7))
    # Degenerate reciprocal triangle and all-zero costs.
    assert optimum((Q(1,2), Q(1), Q(1))) == ("degenerate", 1)
    assert optimum((Q(1,3),)*3) == ("zero", Q(1,9))
    # Counterexample to always testing Shifts for independent channels.
    rate = (Q(3,4), Q(1), Q(1))
    x = tuple(r*r for r in rate)
    w,D = parameters(x)
    shift = (sum(w)+3*D)/4
    i,j,k = Q(1,2), Q(2,11), Q(2,11)
    e2 = (1-i)*j*(1-k)
    assert e2 == i*(1-j)*k == Q(9,121)
    score = w[0]*i*j+w[1]*(1-i)*k+w[2]*(1-j)*(1-k)+6*D*e2
    assert shift == Q(61,64) < 1 < score == Q(45,44)
    assert optimum(x) == ("triangle", score)
    # The radial bound is attained on U=+/-V only, e.g. at U=V=1/2.
    for sign in SIGNS:
        assert min(hermitian_det(0,0,0,Q(1+s*sign,2)) for s in SIGNS) == 0
    print(f"PASS thresholds | 5/6 < Shifts squared critical retention < 6/7,"
          f" rates (3/4,1,1) give Shifts {shift} vs optimum {score}, radial t^2=1/2")


def main():
    digest = sha256((Path(__file__).resolve().parents[2] / "paper/main.tex").read_bytes()).hexdigest()
    assert digest == SNAPSHOT
    print(f"paper/main.tex sha256 {digest}")
    symbolic()
    pauli_checks()
    in_ball_checks()
    degree_certificate()
    raw_channel_checks()
    profile_checks()
    print("All independent exact checks passed.")


if __name__ == "__main__":
    main()
