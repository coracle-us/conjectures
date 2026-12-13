"""Independent finite tests of the multiplier draft. Standard library only.

Run with python3 -B check.py. Matrices are sparse dictionaries indexed by
tuples of system labels. Calculations use rationals and quadratic integers.
There are no input files and no sampling of floating-point quantities.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


class Root:
    """x + y*w with w an order 3, 4, or 6 root, w^2 = k*w - 1.

    Each test uses one ring. Return ordinary numbers when y vanishes.
    """
    k = 0

    def __new__(cls, x, y):
        if not y:
            return x
        z = super().__new__(cls)
        z.x, z.y = x, y
        return z

    def __eq__(self, z):
        return isinstance(z, Root) and self.x == z.x and self.y == z.y

    def __add__(self, z):
        if isinstance(z, Root):
            return Root(self.x + z.x, self.y + z.y)
        return Root(self.x + z, self.y)

    __radd__ = __add__

    def __mul__(self, z):
        if isinstance(z, Root):
            return Root(self.x*z.x - self.y*z.y,
                        self.x*z.y + self.y*z.x + self.k*self.y*z.y)
        return Root(self.x*z, self.y*z)

    __rmul__ = __mul__

    def conjugate(self):
        return Root(self.x + self.k*self.y, -self.y)


def clean(m):
    return {k: v for k, v in m.items() if v}


def add(*ms):
    out = defaultdict(int)
    for m in ms:
        for k, v in m.items():
            out[k] += v
    return clean(out)


def scale(k, m):
    return {key: k*v for key, v in m.items()} if k else {}


def tensor(a, b):
    return {(i+k, j+h): x*y for (i, j), x in a.items()
            for (k, h), y in b.items()}


def mul(a, b):
    rows = defaultdict(list)
    for (i, j), x in b.items():
        rows[i].append((j, x))
    out = defaultdict(int)
    for (i, j), x in a.items():
        for h, y in rows[j]:
            out[i, h] += x*y
    return clean(out)


def trace(a):
    return sum(x for (i, j), x in a.items() if i == j)


def pairing(a, b):
    return sum(x*b.get((j, i), 0) for (i, j), x in a.items())


def t(a):
    return {(j, i): x for (i, j), x in a.items()}


def bar(a):
    return {key: x.conjugate() for key, x in a.items()}


def star(a):
    return bar(t(a))


def apply(c, x):
    return mul(mul(c, x), star(c))


def relabel(a, f):
    return {(f(i), f(j)): x for (i, j), x in a.items()}


def flip(a, *positions):
    def mix(i, j):
        return tuple(j[k] if k in positions else x for k, x in enumerate(i))
    return {(mix(i, j), mix(j, i)): x for (i, j), x in a.items()}


def ident(*dims):
    return {(i, i): 1 for i in product(*map(range, dims))}


def project(ket, norm2):
    return {(i, j): F(1, norm2)*x*y.conjugate()
            for i, x in ket.items() for j, y in ket.items()}


def P(d):
    return project({(i, i): 1 for i in range(d)}, d)


def Q(d):
    return scale(F(1, d*d-1), add(ident(d, d), scale(-1, P(d))))


def swap(d):
    return {((i, j), (j, i)): 1 for i, j in product(range(d), repeat=2)}


def rank(real_coeffs):
    """Exact row elimination on a real matrix with arbitrary index labels."""
    rows = defaultdict(dict)
    for (i, j), x in real_coeffs.items():
        rows[i][j] = F(x)
    pivots = {}
    for row in rows.values():
        while row:
            c = min(row)
            if c not in pivots:
                pivots[c] = row
                break
            r = pivots[c]
            q = row[c]/r[c]
            for j, x in r.items():
                row[j] = row.get(j, 0) - q*x
            row = clean(row)
    return len(pivots)


def resource(a, b, p):
    return add(scale(1-p, tensor(Q(a), Q(b))), scale(p, tensor(P(a), P(b))))


def threshold(a, b):
    return F(1, a*b+b-a)


def sectors(a, s):
    b = a*s
    r = threshold(a, b)
    # Construct a*J by matching disjoint groups and vectorize into pair order.
    j = {((x, a*k+x), (y, a*k+y)): 1 for k in range(s)
         for x, y in product(range(a), repeat=2)}
    require(rank(j) == s and mul(j, j) == scale(a, j), 'J rank')
    ket = {(x, y, z, h): v for ((x, z), (y, h)), v in j.items()}
    rho = project(ket, s*a*a)
    pa = pairing(rho, tensor(P(a), ident(b, b)))
    pb = pairing(rho, tensor(ident(a, a), P(b)))
    pab = pairing(rho, tensor(P(a), P(b)))
    require(trace(rho) == 1 and pa == pb == pab == F(1, a*a), 'J sectors')
    require(r < pab, 'mixing range')
    # An entangled Werner seed with exactly two nonzero coefficients.
    seeds = [{(0, 0, 0, 0): 1}, {(0, 1, 0, 0): 1},
             {(0, 1, 0, 1): 1, (1, 0, 1, 0): 1}, {(0, 1, 0, 1): 1}]
    observables = [tensor(swap(a), ident(b, b)), tensor(ident(a, a), swap(b)),
                   tensor(swap(a), swap(b))]
    moments = []
    for k, v in enumerate(seeds):
        m = {((x, z), (y, h)): u for (x, y, z, h), u in v.items()}
        require(rank(m) == 1 + (k == 2), 'seed rank')
        moments.append(tuple(pairing(project(v, len(v)), f) for f in observables))
    require(moments == [(1, 1, 1), (0, 1, 0), (0, 0, 1), (0, 0, 0)], 'swaps')

    def sign_space(d, sign):
        return scale(F(1, 2), add(ident(d, d), scale(sign, swap(d))))

    blocks = {(u, v): tensor(sign_space(a, u), sign_space(b, v))
              for u, v in product((1, -1), repeat=2)}
    for p in [F(0), r/3, r, 2*r]:
        tau = resource(a, b, p)
        pt = flip(tau, 1, 3)
        require(trace(tau) == trace(pt) == 1 and flip(pt, 1, 3) == tau, 'trace')
        ev = {uv: pairing(block, pt)/trace(block) for uv, block in blocks.items()}
        require(pt == add(*(scale(ev[uv], block) for uv, block in blocks.items())),
                'joint sign decomposition')
        for (u, v), value in ev.items():
            require(value == ((1-p)/((a+u)*(b+v))+p*u*v)/(a*b), 'spectrum')
        require((min(ev.values()) > 0) == (p < r), 'strict positivity')
        require((min(ev.values()) >= 0) == (p <= r), 'PPT')
        if p == r:
            require([uv for uv, x in ev.items() if x == 0] == [(1, -1)], 'kernel')
        if p <= r:
            weights = [a*p, (b-a)*p, (a*b-a)*p, 1-p/r]
            require(sum(weights) == 1 and min(weights) >= 0, 'weights')
            for col, obs in enumerate(observables):
                require(pairing(obs, pt) == sum(w*m[col] for w, m in zip(weights, moments)),
                        'Werner decomposition')
            bell = { ((), (x, x)): 1 for x in range(a) }
            require(scale(F(1, a), apply(tensor(bell, ident(b, b)), tau)) == scale(p, P(b)),
                    'Bell contraction')
    print(f'pair a={a} b={b}  rank(J)={s}  p*={r}  kernel at p*={trace(blocks[1,-1])}')


def transpose_test(ell, h, k, rng):
    Root.k = 0

    def draw(rows, cols):
        return clean({(i, j): Root(rng.randrange(-2, 3), rng.randrange(-2, 3))
                      for i in product(*map(range, rows)) for j in product(*map(range, cols))})

    y = draw(k, (3,))
    eta = mul(y, star(y))
    w = draw(h, h)
    w = add(w, star(w))
    c, d = draw((h[0],), (ell, k[0])), draw((h[1],), (ell, k[1]))
    # Keep P_l unnormalized. Both sides are multiplied by l*Tr(eta).
    seed = scale(ell, P(ell))
    prod = tensor(c, d)
    def filtered(z):
        xin = relabel(tensor(seed, z), lambda i: (i[0], i[2], i[1], i[3]))
        return apply(prod, xin)
    x = {}
    for i, j, u, v in product(*map(range, h+k)):
        x[i, j, u, v] = sum(c.get(((i,), (r, u)), 0)*d.get(((j,), (r, v)), 0)
                           for r in range(ell))
    lhs = pairing(tensor(w, eta), project(x, 1))
    rhs = pairing(w, filtered(t(eta)))
    require(lhs == rhs and isinstance(lhs, F), 'full transpose')
    require(all(lhs != pairing(w, filtered(z)) for z in [eta, flip(eta, 0), flip(eta, 1)]),
            'improper transpose went undetected')
    # Bob's partial transpose conjugates his filter, unlike the preceding identity.
    a, b = draw((2,), (k[0],)), draw((2,), (k[1],))
    out = flip(apply(tensor(a, b), eta), 1)
    require(out == apply(tensor(a, bar(b)), flip(eta, 1)), 'Bob conjugation')
    require(out != apply(tensor(a, b), flip(eta, 1)), 'missed Bob conjugation')
    print(f'complex contractions l={ell} H={h} K={k}  scaled expectation={lhs}')


def teleport(a):
    # Bell bras are unnormalized. On Bob's side fold the correction into his bra.
    Root.k = {2: 0, 3: -1, 4: 0, 6: 1}[a]
    w = -1 if a == 2 else Root(0, 1)
    phases = [1]
    for _ in range(a):
        phases.append(phases[-1]*w)
    require(phases[-1] == 1 and sum(phases[:-1]) == 0, 'phase order')
    bras = [{((), ((y+v) % a, y)): phases[(u*y) % a]
             for y in range(a)} for u, v in product(range(a), repeat=2)]
    require(add(*(mul(star(c), c) for c in bras)) == scale(a, ident(a, a)),
            'complete Alice measurement')
    seed_and_data = [relabel(tensor(P(a), z), lambda i: (i[0], i[2], i[1], i[3]))
                     for z in [P(a), Q(a)]]
    success = []
    for c in bras:
        require(trace(mul(c, star(c))) == a, 'Bob effect')
        effect = tensor(c, bar(c))
        good, bad = (trace(apply(effect, z))*F(1, a*a) for z in seed_and_data)
        require(good == F(1, a*a) and bad == 0, 'individual Bell branch')
        success.append(good)
    require(sum(success) == 1, 'sum of success branches')
    print(f'Bell protocol a={a}  matched branches={len(bras)}  good={success[0]} each  bad=0')


def repeated(ell, a, s, n):
    b = a*s
    p = threshold(a, b)/3
    state = P(ell)
    d = ell
    for step in range(1, n+1):
        require(d % a == 0, 'divisibility')
        split = relabel(state, lambda i: (i[0]//a, i[1]//a, i[0] % a, i[1] % a))
        # One retained matched result, summed over the a^2 equiprobable choices.
        joint = tensor(split, resource(a, b, p))
        effect = {((i, j), (i, j, r, h, r, h)): 1
                  for i, j, r, h in product(range(d//a), range(d//a), range(a), range(a))}
        out = apply(tensor(effect, ident(b, b)), joint)
        state = relabel(out, lambda i: (b*i[0]+i[2], b*i[1]+i[3]))
        d *= s
        require(state == scale(p**step, P(d)), 'normalized finite powers', step)
    print(f'repeated l={ell} a={a} s={s} n={n}  output dimension={d}  success={trace(state)}')


def werner(d):
    a, s = 2, (d+1)//2
    b = a*s
    p = threshold(a, b)/2
    alpha = F(d, d-1)
    rho = add(ident(d, d), scale(-alpha/d, swap(d)))
    w = flip(rho, 1)
    require(w == add(ident(d, d), scale(-alpha, P(d))), 'Werner PT')
    require(1-alpha/d >= 0 and 1-alpha < 0, 'Werner validity')
    require([j for j in range(1, d+1) if 1-alpha*j/d < 0] == [d], 'negative rank')
    # A rank-two ket witnessing W tensor tau directly, including odd d < b.
    x = {(i, j, r, r, i, j): 1 for i, j, r in product(range(d), range(d), range(a))}
    require(rank({((i, u, y), (j, v, z)): t0 for (i, j, u, v, y, z), t0 in x.items()}) == 2,
            'negative probe rank')
    value = pairing(tensor(w, resource(a, b, p)), project(x, 1))
    require(value == p*a*d*(1-alpha)/b and value < 0, 'negative probe expectation')
    print(f'Werner d=h={d}  minimal budget={s}  rank-two unnormalized value={value}')


def relaxation():
    # Extreme two-coordinate patterns for the symmetrized fixed-position
    # relaxation. Good mass g_i at multiplicity i, error e_j at multiplicity j
    # obey (s-1)*i*g_i <= j*e_j. Test both constants at the limiting equality.
    count = 0
    for n in range(1, 15):
        for s in range(2, 13):
            for i, j in product(range(1, n+1), repeat=2):
                g, e = j, (s-1)*i
                delta = F(e, g+e)
                require(n*s*delta >= s-1 and (s+n-1)*delta >= s-1, 'error bound')
                require(((s+n-1)*delta == s-1) == (i == 1 and j == n), 'sharp relaxation')
                count += 1
    print(f'approximate-target mass inequality  two-coordinate rays={count}')


def convention_test():
    # Discard tau, embed the unaltered seed on two of four levels.
    seed = P(2)
    overlap = pairing(P(4), seed)
    p = threshold(2, 4)
    require(overlap == F(1, 2) and 2*overlap-1 <= p, 'squared overlap')
    require(4*overlap > (1+p)**2, 'root fidelity must violate the stated bound')
    print(f'overlap control  Tr(P4*seed)={overlap}  root fidelity would fail')


def main():
    for a, s in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2)]:
        sectors(a, s)
    rng = Random(761925)
    for case in [(1, (2, 3), (3, 2)), (2, (3, 2), (2, 2)), (3, (2, 4), (2, 3))]:
        transpose_test(*case, rng)
    for a in [2, 3, 4, 6]:
        teleport(a)
    for case in [(2, 2, 2, 3), (4, 2, 3, 2), (3, 3, 2, 2)]:
        repeated(*case)
    for d in range(3, 9):
        werner(d)
    relaxation()
    convention_test()
    print('PASS. Exact finite checks only. Universal statements require proof.')


if __name__ == '__main__':
    main()
