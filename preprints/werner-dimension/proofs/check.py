"""Independent finite checks for the dimension manuscript. Python standard library.

No manuscript source or project code is loaded. All quantities are integers,
fractions, or Gaussian integers. Permutations are zero-based, old site -> new.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, lcm


@cache
def perms(n):
    return tuple(permutations(range(n)))


def moved(w, p):
    z = [None] * len(w)
    for i, j in enumerate(p):
        z[j] = w[i]
    return tuple(z)


def compose(p, q):
    return tuple(p[i] for i in q)


def cycle(n, *sites):
    p = list(range(n))
    for a, b in zip(sites, sites[1:] + sites[:1]):
        p[a - 1] = b - 1
    return tuple(p)


@cache
def cyc(p):
    todo = set(range(len(p)))
    lengths = []
    while todo:
        i = next(iter(todo))
        m = 0
        while i in todo:
            todo.remove(i)
            i = p[i]
            m += 1
        lengths.append(m)
    return tuple(sorted(lengths, reverse=True))


def cross(p, q, j):
    return tuple(x + p if x < j else x - p if p <= x < p+j else x
                 for x in range(p + q))


def outer(u, v):
    return {x+y: a*b for x, a in u.items() for y, b in v.items()}


def overlap(v, pi):
    return Q(sum(c*v.get(moved(w, pi), 0) for w, c in v.items()),
             sum(c*c for c in v.values()))


def target4(x, pi):
    return {(1,1,1,1):1, (2,1,1):x, (2,2):x,
            (3,1):(3*x-1)/2, (4,):(3*x-1)/2}[cyc(pi)]


def threshold(a):
    return Q(3*a-2, 11*a-10)


def four_site():
    singlet = {(0,1):1, (1,0):-1}
    z, w = {(0,0):1}, {(1,1):1}
    seed = outer(outer({(0,):1}, singlet), {(1,):1})
    singletons = [{moved(t, (0,)+sig): v for t, v in seed.items()}
                  for sig in permutations(range(1, 4))]
    mid = [outer(singlet, z), outer(z, singlet)]
    pairs = [outer(z, w), *mid, outer(singlet, singlet)]
    sample = [cycle(4,1,2), cycle(4,1,3), cycle(4,1,2,3),
              compose(cycle(4,1,2), cycle(4,3,4)), cross(2,2,2),
              cycle(4,1,2,3,4), cycle(4,1,3,2,4)]
    expected_pair = [[1,0,0,1,0,0,0],
                     [0,Q(1,2),0,-1,0,Q(-1,2),0],
                     [-1,Q(1,2),Q(-1,2),1,1,Q(1,2),-1]]
    for pi in perms(4):
        s = sum(overlap(v, pi) for v in singletons)/6
        if cyc(pi) in ((2,1,1), (3,1)):
            should = {(2,1,1): [Q(1,3),0], (3,1): [Q(-1,6),Q(-1,2)]}
            assert s == should[cyc(pi)][pi[0]==0]
        else:
            assert s == {(2,2):Q(1,3), (4,):Q(-1,6), (1,1,1,1):1}[cyc(pi)]
        full = sum(moved(t,pi)==t for t in permutations((0,0,1,1)))
        assert Q(full,24) == target4(Q(1,3), pi)
        for x in [Q(1,4),Q(1,3),Q(7,23)]:
            assert (4*x-1)/3 + (1-x)*(pi[0]==0)/3 + (1-x)*s == target4(x, pi)
        rest = [overlap(v,pi) for v in pairs]
        if pi in sample:
            v = [rest[0], (rest[1]+rest[2])/2, rest[3]]
            assert v == [row[sample.index(pi)] for row in expected_pair]
        for a in range(2,11):
            M = {(i,i):1 for i in range(a)}
            mm = overlap(outer(M,M), pi)
            if pi in sample:
                t = Q(1,a)
                assert mm == [1,t,t,1,1,t,1][sample.index(pi)]
            weighted = (a*mm+(a-1)*(4*rest[0]+2*sum(rest[1:])))/(11*a-10)
            assert weighted == target4(threshold(a), pi)
            for x in [threshold(a),Q(1,4),Q(1,3)]:
                if pi == perms(4)[0]:
                    sub = [p for p in perms(4) if set(p[:2])=={0,1}]
                    for j, y in enumerate([(1+3*x)/4,(11*x-3)/8,(5*x-1)/4]):
                        assert sum(target4(x,compose(g, cross(2,2,j))) for g in sub)/4 == y
    print("Four-site data: all 24 permutations, both seed tables, singleton endpoints,"
          " and balanced thresholds a=2..10 passed.")


def solve(A, b):
    """Exact solution, free coefficients set to zero even if basis redundant."""
    n = len(b)
    a = [list(map(Q,row))+[Q(t)] for row,t in zip(A,b)]
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((i for i in range(k,n) if a[i][j]),None)
        if i is None:
            continue
        a[i],a[k]=a[k],a[i]
        a[k]=[x/a[k][j] for x in a[k]]
        for i in range(n):
            if i != k:
                a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[k])]
        pivots.append(j)
    assert all(not any(row) for row in a[len(pivots):])
    coeff=[Q(0)]*n
    for i,j in enumerate(pivots):
        coeff[j]=a[i][-1]
    return coeff


def reconstruct(a, n, key, target):
    """Form the physical matrix by summing permutations, solving linear moment equations."""
    orbits = defaultdict(list)
    for p in perms(n):
        orbits[key(p)].append(p)
    cols = list(orbits.values())
    reps = [c[0] for c in cols]
    A = [[sum(a**len(cyc(compose(g,h))) for g in col) for col in cols]
         for h in reps]
    c = solve(A,[target(r) for r in reps])
    scale = lcm(*(value.denominator for value in c))
    mat = Counter()
    for col, v in zip(cols,c):
        val = int(v*scale)
        if val:
            for g in col:
                for u in product(range(a), repeat=n):
                    mat[moved(u,g),u] += val
    mat = {k:v for k,v in mat.items() if v}
    assert all(mat[v,u]==x for (u,v),x in mat.items())
    for g in perms(n):
        got = sum(mat.get((w,moved(w,g)),0) for w in product(range(a),repeat=n))
        assert Q(got,scale)==target(g), (a,n,g,got,target(g))
    return mat


def transpose_pair(x,y,sites):
    u,v=list(x),list(y)
    for i in sites:
        u[i],v[i]=v[i],u[i]
    return tuple(u),tuple(v)


def rank_if_psd(A):
    """Integer congruence by positive Schur pivots. -1 denotes a negative direction."""
    n = len(A)
    rank = 0
    for k in range(n):
        pivot = A[k][k]
        if pivot < 0 or (not pivot and any(A[k][k+1:])):
            return -1
        if pivot:
            rank += 1
            common = 0
            for i in range(k+1,n):
                for j in range(i,n):
                    z = pivot*A[i][j]-A[k][i]*A[k][j]
                    A[i][j] = z
                    common = gcd(common,z)
            if common>1:
                for i in range(k+1,n):
                    for j in range(i,n):
                        A[i][j] //= common
    return rank


def pt_rank(mat, a, sites):
    """Split the partial transpose by signed letter counts, verifying all entries."""
    blocks=defaultdict(dict)
    def weight(x):
        z=[0]*a
        for i,k in enumerate(x):
            z[k] += -1 if i in sites else 1
        return tuple(z)
    for (x,y),value in mat.items():
        u,v=transpose_pair(x,y,sites)
        label=weight(u)
        assert label==weight(v)
        blocks[label][u,v]=value
    rank=0
    for B in blocks.values():
        words=sorted({u for u,v in B})
        rank1=rank_if_psd([[B.get((u,v),0) for v in words] for u in words])
        if rank1==-1:
            return -1
        rank+=rank1
    return rank


def cuts(n):
    for k in range(n-1):
        for zz in combinations(range(1,n),k):
            yield (0,)+zz


def four_matrices():
    count=0
    for a in [2,3,4]:
        for x in [Q(1,4),threshold(4),threshold(3),Q(1,3)]:
            mat=reconstruct(a,4,cyc,lambda g:target4(x,g))
            assert pt_rank(mat,a,())>0
            for sites in cuts(4):
                assert (pt_rank(mat,a,sites)>0)==(len(sites)!=2 or x>=threshold(a))
                count+=1
    print("Four-site physical matrices: a=2,3,4 at x=1/4,5/17,7/23,1/3 passed",count,"cut tests.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    four_site()
    four_matrices()
