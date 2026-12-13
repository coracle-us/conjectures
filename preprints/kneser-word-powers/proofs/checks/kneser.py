"""Orbit coordinates and literal subset check. No prime reductions, Python 3.9+."""
if not __debug__:
    raise RuntimeError("These checks require Python assertions")

from math import comb, gcd
from itertools import combinations

def step(t,u,r,q):
    # X is current u-set, |X intersection Y| = r. For Z disjoint from X,
    # choose q elements inside Y\X and the rest outside X union Y.
    return (-1)**u*comb(u-r,q)*comb(t+r,u-q)

def mult(A,x):
    return [sum(a*b for a,b in zip(row,x))for row in A]

def full(t,u,L):
    V=[set(k)for k in combinations(range(t+2*u),u)]
    Y=V[0]
    A=[[(-1)**u*int(not(X&Z))for Z in V]for X in V]
    d=[row[0]-int(i==0) for i,row in enumerate(A)]
    for i in range(L+1):
        yield [(len(X&Y),v)for X,v in zip(V,d)]
        d=mult(A,d)

def check(t,u,L,literal):
    A=[[step(t,u,r,q) for q in range(u+1)]for r in range(u+1)]
    v=[row[u]-int(r==u)for r,row in enumerate(A)]
    g=gcd(*(comb(t+j,j)for j in range(1,u+1)))
    if literal:fl=full(t,u,L)
    for m in range(L+1):
        if literal:
            for r,w in next(fl):assert v[r]==w
        b=gcd(*v)
        assert b==g**m,(t,u,m,v,g)
        v=mult(A,v)
    return g

if __name__=="__main__":
    print('literal+orbit cases')
    for t in range(1,7):
        for u in range(1,min(3,t)+1):
            print(t,u,check(t,u,6,True))
    count=0
    for t in range(1,81):
        for u in range(1,min(40,t)+1):
            check(t,u,18,False);count+=1
    print(count,'orbits pass for each of 19 times')

