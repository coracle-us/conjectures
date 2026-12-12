"""Exact family witnessing the sharp R^2/K exponent. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def signed(columns, i):
    """Compute the signed minor by fraction-preserving elimination."""
    rows = [list(row) for j,row in enumerate(columns) if j!=i]
    det = (-1)**i
    for a in range(len(rows)):
        if not rows[a][a]:
            b = next((b for b in range(a+1,len(rows)) if rows[b][a]), None)
            if b is None:
                return 0
            rows[a],rows[b] = rows[b],rows[a]
            det *= -1
        det *= rows[a][a]
        for b in range(a+1,len(rows)):
            if rows[b][a]:
                c = Q(rows[b][a],rows[a][a])
                for j in range(a,len(rows)):
                    rows[b][j] -= c*rows[a][j]
    return det


def inner(x,y):
    return sum(a*b for a,b in zip(x,y))


def run(n,r,a):
    sites = range(n)
    U = range(r+1)
    A = list(range(r+1,n))
    v = ([(1,)]*(n-1)+[(1-n,)] if r==1 else
         [tuple((-1)**(n-1-i)*comb(n-1,i)*(i+1)**k for k in range(r)) for i in sites])
    q = [int(i==r)-int(i==n-1) for i in sites]
    x = [v[i]+(a*q[i],)+(0,)*(n-r-2) for i in sites]
    if len(A)==1:
        terms = [(a/signed(x,0), x)]
    else:
        base = x.copy()
        for j in A:
            base[j] = (0,)*(r+1)+tuple((1+j)**l for l in range(len(A)-2))+(0,)
        terms = [(1,base)]
        for j in A:
            k = A[(A.index(j)+1)%len(A)]
            cols = base.copy()
            cols[j],cols[k] = x[j],(0,)*(n-2)+(1,)
            terms.append((a/signed(cols,j),cols))
    tr = sum(b*c*prod(inner(xs[i],ys[i]) for i in sites)
             for b,xs in terms for c,ys in terms)
    assert tr>0
    y = [tuple(sum(b*signed(xs,i)*xs[i][j] for b,xs in terms)
               for j in range(n-1)) for i in sites]
    assert all(yi==tuple(a*t for t in xi) for yi,xi in zip(y,x))
    R = sum(inner(t,t) for t in y)
    K = sum(sum(row)**2 for row in zip(*y))
    Cq = 0
    for S in combinations(sites,r+1):
        c = ([v[S[1]][0],-v[S[0]][0]] if r==1 else
             [prod(i-j for j in sites if j not in S) for i in S])
        K += sum(sum(ci*y[i][j] for ci,i in zip(c,S))**2 for j in range(n-1))
        Cq += sum(ci*q[i] for ci,i in zip(c,S))**2
    assert Cq>0 and K==a**4*Cq
    assert R==a**2*(sum(inner(t,t) for t in v)+2*a*a)
    return tr, [b for b,xs in terms]


if __name__ == '__main__':
    count=0
    for n in range(3,9):
        for r in range(1,n-1):
            data=[run(n,r,Q(1,b)) for b in (2,5,19,101)]
            assert all(coef==data[0][1] for _,coef in data)
            assert all(x[0] >= y[0] for x,y in zip(data,data[1:]))
            count+=len(data)
    print(count,'exact single-block examples passed, including all-singleton endpoints')
