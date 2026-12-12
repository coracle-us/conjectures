#!/usr/bin/env python3
"""Exact family from 'Separable on every cut'. No numerical linear algebra.

Run without arguments for the finite regressions. For instance
    python3 verify/boundary.py 5 4 2 --state
prints coefficients in sum_sigma coeff[sigma] P_sigma^*. Site and permutation
indices printed here start at 1. --reading 1,3,2,4,5 avoids n! expansion.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations, permutations
import json
from math import comb, factorial, prod
import sys


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def desc(p):
    seen = set()
    lengths = []
    for i in p:
        if i in seen:
            continue
        j, count = i, 0
        while j not in seen:
            seen.add(j)
            count += 1
            j = p[j]
        lengths.append(count)
    return tuple(sorted(lengths))


def inv(p):
    return tuple(p.index(i) for i in range(len(p)))


def compose(t, p):
    return tuple(t[i] for i in p)


def sign(p):
    return (-1)**(len(p) - len(desc(p)))


def eliminate(a):
    """Square system in augmented form, reduced exactly."""
    a = [list(map(Q, row)) for row in a]
    for i in range(len(a)):
        k = next(j for j in range(i, len(a)) if a[j][i])
        a[i], a[k] = a[k], a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(len(a)):
            if j != i and a[j][i]:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [r[-1] for r in a]


def central(n, d, ps):
    """Solve only on conjugacy classes, then confirm all equations."""
    classes = {}
    for p in ps:
        classes.setdefault(desc(p), []).append(inv(p))
    matrix = []
    for parts, orbit in classes.items():
        t = orbit[0]
        lhs = [sum(d**len(desc(compose(t, p))) for p in other)
               for other in classes.values()]
        matrix.append(lhs + [Q(1,(n-2)**(n-len(parts)))])
    system = matrix[:]
    if d == n-1:
        # The one-dimensional sign kernel in the group algebra.
        system[-1] = [sign(c[0])*len(c) for c in classes.values()] + [0]
    v = eliminate(system)
    assert all(dot(row[:-1],v)==row[-1] for row in matrix)
    return dict(zip(classes, v, strict=True))


def design(n, r):
    if r == 1:
        x = [[1]]*(n-1)+[[1-n]]
    else:
        x = [[(-1)**(n-i)*comb(n-1,i-1)*i**j for j in range(r)]
             for i in range(1,n+1)]
    assert all(sum(row)==0 for row in zip(*x))
    G = [[dot(u,v) for v in x] for u in x]
    circuits = []
    for U in combinations(range(n),r+1):
        c = [0]*n
        if r == 1:
            i,j = U
            c[i],c[j] = x[j][0], -x[i][0]
        else:
            for i in U:
                c[i] = prod(i-j for j in range(n) if j not in U)
        assert all(c[i] for i in U)
        assert all(dot(c,g)==0 for g in G)
        circuits.append(c)
    # Independent determinant expansion, avoiding a symbolic library.
    for U in combinations(range(n),r):
        if r>7:
            assert all(x[i][0] for i in U)
            continue     # nonzero Vandermonde factors
        assert sum(sign(p)*prod(x[i][p[j]] for j,i in enumerate(U))
                   for p in permutations(range(r)))
    return G, circuits


def family(n,d,r,expand=False,one=None,check=False):
    if not (n>=3 and d>=n-1 and 1<=r<=n-2):
        raise ValueError("require n>=3, d>=n-1, 1<=r<=n-2")
    G, circuits = design(n,r)
    H, m = factorial(n), n-2
    s = sum(G[i][i] for i in range(n))
    C = max(abs(x) for v in circuits for x in v)
    L = 2*s+n**n
    T = n*(1+2*s)**2*(2*L)**(2*n)
    B = n*n*H*(1+r*C+r*C*C)**2
    Kmax = (1+len(circuits))*n*C*C*H
    t = Q(1,4*m**(2*n)*H*(s+T))
    mu0 = Q((n-1)*s,H)
    R0 = t*s/(1+t*mu0)
    delta = R0**2/(B*Kmax+3*R0**2)
    scale = (1-delta)/(1+t*mu0)
    assert 0<delta<1 and t*(s+T)*H*m**(2*n)==Q(1,4)

    def mu(p):
        return Q((n-1)*sign(p)*sum(G[i][j] for i,j in enumerate(p)),H)

    def reading(p):
        power = n-len(desc(p))
        return scale*(Q(1,m**power)+t*mu(p))+Q(delta,d**power)

    def readings(Y):
        R = sum(Y[i][i] for i in range(n))
        K = sum(dot(c,[dot(c,row) for row in Y]) for c in [[1]*n]+circuits)
        return R,K

    fac = prod(d-i for i in range(n-1))
    Y = [[scale*t*G[i][j]+delta*Q(fac*((d+1)*(i==j)-1),d**n)
          for j in range(n)] for i in range(n)]
    R,K = readings(Y)
    excess = 2*R0*R-B*K-R0**2
    assert excess>=delta*R0**2>0
    assert reading(tuple(range(n)))==1 and readings(G)==(s,0)
    assert 0<K<=delta*Kmax and R<=H
    coeffK = sum(Q(n*dot(c,c)-sum(c)**2,n) for c in circuits)
    assert coeffK>0
    levels = {}
    for k in range(n+1):
        if k==n-1:
            continue
        a = max(0,min(k,n-1)-r)
        item = {"mass_pole":a,"noise_power":str(Q(1+a,a)) if a else None,
                "admitted_at_displayed_delta":a==0}
        if a:
            item["D"] = H*(4*n*r*r*C*C*(C+1)**2)**(a+1)
        levels[str(k)] = item
    out = dict(n=n,d=d,r=r,G=G,circuits=circuits,t=t,delta=delta,R0=R0,B=B,
               R=R,K=K,witness= -excess,K_on_P0=coeffK,by_singletons=levels)
    if one is not None:
        p=tuple(int(x)-1 for x in one.split(","))
        if sorted(p)!=list(range(n)):
            raise ValueError("reading takes a comma-separated one-based permutation")
        out["reading"]={one:reading(p)}
    if expand or check:
        ps = list(permutations(range(n)))
        ys = [[0]*n for _ in range(n)]
        table = {p:reading(p) for p in ps}
        for p,v in table.items():
            b = sign(p)*v
            for i,j in enumerate(p):
                ys[i][j] += b
        assert Y==ys
        b0 = central(n,d,ps)
        c = {p:scale*(b0[desc(p)]+t*mu(p)/((d+1)*fac))
                + (Q(delta,d**n) if p==ps[0] else 0) for p in ps}
        assert all(c[p]==c[inv(p)] for p in ps)
        # Check against direct contraction, all readings in small orders.
        ci = {inv(p):v for p,v in c.items()}
        sample = ps if n<=5 else ps[::max(1,len(ps)//9)]
        for p in sample:
            assert table[p]==sum(v*d**len(desc(compose(p,q))) for q,v in ci.items())
        if expand:
            out["permutations"] = [
                {"sigma":[i+1 for i in p],"mu":table[p],"coefficient":c[p]} for p in ps]
        out["checked_moments"] = len(ps)
        out["direct_contractions"] = len(sample)
    return out


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n_d_r",type=int,nargs="*")
    ap.add_argument("--state",action="store_true")
    ap.add_argument("--reading")
    arg=ap.parse_args()
    if len(arg.n_d_r)==3:
        out=family(*arg.n_d_r,expand=arg.state,one=arg.reading)
    elif arg.n_d_r or arg.state or arg.reading:
        ap.error("supply n d r together")
    else:
        cases=[]
        for n in range(3,9):
            for d in (n-1,n+1):
                for r in range(1,n-1):
                    f=family(n,d,r,check=n<=6)
                    cases.append({k:f[k] for k in ("n","d","r","checked_moments","direct_contractions") if k in f})
        out={"cases":cases,"example":family(4,3,1,expand=True)}
    print(json.dumps(out,default=str,sort_keys=True,indent=2))


if __name__=="__main__":
    main()
