"""Independent boundary checks. Standard library, integer and fractional arithmetic only."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial as fac, prod


def sign(word):
    return (-1)**sum(x > y for x, y in combinations(word, 2))


def word_checks(n, d):
    # |w><z| maps to (<Y_i z,Y_j w>)_ij. Compare each nonzero entry,
    # including pairs with no matching permutation, without determinant formulas.
    I = range(n)
    words = list(product(range(d), repeat=n))
    perms = list(permutations(I))
    pwords = {p: [tuple(w[i] for i in p) for w in words] for p in perms}
    direct, trace = defaultdict(int), defaultdict(int)
    for p in perms:
        for w, z in zip(words, pwords[p]):
            for i, j in enumerate(p):
                trace[w, z, i, j] += sign(p)
    buckets = defaultdict(list)
    for w in words:
        for j, x in enumerate(w):
            rest = w[:j]+w[j+1:]
            if len(set(rest)) == n-1:
                buckets[x, tuple(sorted(rest))].append((w, j, (-1)**j*sign(rest)))
    for entries in buckets.values():
        for (w,j,a), (z,i,b) in product(entries, repeat=2):
            direct[w,z,i,j] += a*b
    assert direct == {k:v for k,v in trace.items() if v}

    # The skew test multiplied by i gives a Hermitian target. Real symmetric
    # examples alone cannot tell whether a transpose was accidentally taken.
    v = [1]*(n-1)+[1-n]
    for g in (lambda i,j: v[i]*v[j],
              lambda i,j: int((j-i)%n == 1)-int((i-j)%n == 1)):
        mu = {p: sign(p)*(n-1)*sum(g(i,j) for i,j in enumerate(p)) for p in perms}
        divisor = (d+1)*prod(d-i for i in range(n-1))
        for q in perms:
            # tr(P_p^* P_q) by direct comparison of tensor basis words.
            assert sum(mu[p]*sum(x==y for x,y in zip(pwords[p],pwords[q]))
                       for p in perms) == divisor*mu[q]
        for i, j in product(I, repeat=2):
            assert sum(sign(p)*mu[p] for p in perms if p[i]==j) == fac(n)*g(i,j)
    print('word and section checks', n, d, 'matrix units', len(words)**2)


# Gaussian fractions for genuinely complex rank-one columns.
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])


def mul(x,y):
    a,b = x
    c,d = y
    return (a*c-b*d, a*d+b*c)


def div(x,y):
    a,b = y
    return mul(x, (Q(a,a*a+b*b),Q(-b,a*a+b*b)))


def pair_check(v, pairs):
    # Test crossing, nonadjacent pairs in the given order. Build each term
    # as a list of integer columns with one Gaussian rational coefficient.
    n = len(v)
    anchor = next(((i,j) for i,j in pairs if add(v[i],v[j]) != (0,0)),None)
    dim = n-1
    zero = (0,0)
    unit = lambda i: tuple(int(i==a) for a in range(dim))
    axis = 0 if anchor else dim-1
    shift = 2 if anchor else 0
    def base(i):
        return (0,)*shift+tuple((i+1)**k for k in range(n-2-shift))+(0,)
    def minor(cols, i):
        # Direct expansion using the coordinate basis. Zero rows prune fast.
        nz = [[(a,c) for a,c in enumerate(col) if c] for j,col in enumerate(cols) if i!=j]
        ans = 0
        for term in product(*nz):
            rows, coeffs = zip(*term)
            if len(set(rows))==dim:
                ans += (-1)**i*sign(rows)*prod(coeffs)
        return ans
    cols = [base(i) for i in range(n)]
    terms = []
    if anchor:
        i,j = anchor
        cols[i],cols[j] = unit(0),unit(1)
        s = add(v[i],v[j])
        terms.append([(div(v[i],s),{i:unit(0),j:unit(1)}),
                      (div(mul((-1,0),v[j]),s),{i:unit(1),j:unit(0)})])
    for pair in pairs:
        if pair == anchor:
            continue
        block = [((1,0),{})]
        for i,j in ([pair,pair[::-1]] if anchor else [pair]):
            changed = {i:unit(axis),j:unit(dim-1)}
            c = minor([changed.get(k,col) for k,col in enumerate(cols)],i)
            assert c and abs(c)>=1
            block.append((div(v[i],(c,0)),changed))
        terms.append(block)
    actual = [[zero]*dim for _ in v]
    for choices in product(*terms):
        scalar = (1,0)
        x = cols.copy()
        for coeff, changes in choices:
            scalar = mul(scalar,coeff)
            for k,c in changes.items():
                x[k]=c
        for i,col in enumerate(x):
            det = minor(x,i)
            if det:
                for a,y in enumerate(col):
                    actual[i][a] = add(actual[i][a],mul(scalar,(det*y,0)))
    assert actual == [[z if a==axis else zero for a in range(dim)] for z in v]
    print('direct minors for pairs', pairs, 'anchor', anchor)


def constants(n,r):
    idx = range(1,n+1)
    if r == 1:
        v = {i:(1 if i<n else 1-n,) for i in idx}
    else:
        v = {i: tuple((-1)**(n-i)*comb(n-1,i-1)*i**k for k in range(r)) for i in idx}
    assert all(sum(v[i][k] for i in idx)==0 for k in range(r))
    C=0
    for U in combinations(idx,r+1):
        c = ([v[U[1]][0], -v[U[0]][0]] if r==1 else
             [prod(i-j for j in idx if j not in U) for i in U])
        assert all(c)
        C=max(C,*map(abs,c))
        assert all(sum(a*v[i][k] for a,i in zip(c,U))==0 for k in range(r))
    s=sum(t*t for col in v.values() for t in col)
    m=n-2
    T=n*(1+2*s)**2*(2*(2*s+n**n))**(2*n)
    t=Q(1,4*m**(2*n)*fac(n)*(s+T))
    for k in (n-1,n):
        assert m**(4*k)*t*t*fac(k)*(s+T)**2<=1
    R0=t*s/(1+t*Q((n-1)*s,fac(n)))
    B=n*n*fac(n)*(1+r*C+r*C*C)**2
    K=(1+comb(n,r+1))*n*C*C*fac(n)
    delta=R0**2/(B*K+3*R0**2)
    assert 0<delta<1
    assert -R0**2*(1-delta)+delta*(B*K+R0**2)==-delta*R0**2<0
    blocks=(n+r)//2
    assert 0<=2*blocks-n<=r and 2*(blocks+1)-n>r


if __name__ == '__main__':
    for n,d in ((3,2),(3,3),(3,4),(4,3),(4,4),(4,5)):
        word_checks(n,d)
    pair_check([(1,0),(1,0),(1,0),(-3,0)], [(3,1),(0,2)])
    pair_check([(2,1),(-1,2),(-2,-1),(1,-2)], [(2,0),(1,3)])
    pair_check([(2,1),(-2,1),(1,1),(-2,-1),(4,0),(-3,-2)], [(3,0),(5,1),(2,4)])
    pair_check([(2,1),(-2,1),(1,1),(-2,-1),(2,-1),(-1,-1)], [(3,0),(4,1),(2,5)])
    for n in range(3,13):
        for r in range(1,n-1):
            constants(n,r)
    print('all 55 circuit, step, noise and parity checks passed')
