"""Rational test for a projected PPT Bose extension obstruction."""
from fractions import Fraction as Q
from itertools import product
def nullspace(rows, n):
    pivots = {}
    for row in rows:
        row = [Q(v) for v in row]
        for j in range(n):
            if not row[j]: continue
            if j in pivots:
                row = [a-row[j]*b for a,b in zip(row,pivots[j])]
            else:
                pivots[j] = [a/row[j] for a in row]
                break
    ans = []
    for j in range(n):
        if j not in pivots:
            basis = [Q(k==j) for k in range(n)]
            for i in sorted(pivots, reverse=True):
                basis[i] = -sum(x*y for x,y in zip(basis,pivots[i]))
            ans.append(basis)
    return ans
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def orthogonal_tiles():
    a,b,c = [(1,0,0),(0,1,0),(0,0,1)]
    d = (1,-1,0)
    e = (0,1,-1)
    s = (1,1,1)
    return ((a,d),(d,c),(c,e),(e,a),(s,s))
D = range(3)
tiles = orthogonal_tiles()
for x,y in tiles:
    for u,v in tiles:
        if (x,y) != (u,v):
            assert dot(x,u)*dot(y,v) == 0
def verify(transpose=False):
    pairs = [(b,a) if transpose else (a,b) for a,b in tiles]
    idx = list(product(D,repeat=3))
    def constraints():
        for a,b in pairs:
            for t in D:
                yield [a[i]*b[l]*(j==t) for i,j,l in idx]
        for i,j,l in idx:
            if i < j:
                yield [int(u==(i,j,l))-int(u==(j,i,l)) for u in idx]
    U = nullspace(constraints(),len(idx))
    r = len(U)
    print('Prolongation dimension', r)
    def get(v,i,j,l):
        return v[i*9+j*3+l]
    def afterGamma():
        for a,b in pairs:
            for t,i,j,l in product(D,repeat=4):
                yield [sum(a[k]*get(u,k,t,l) for k in D) * sum(b[s]*get(v,i,j,s) for s in D)
                       for u,v in product(U,repeat=2)]
    solns = nullspace(afterGamma(),r*r)
    print('Remaining matrix parameters after spectator transpose',len(solns))
    return U, solns
if __name__ == '__main__':
    for transpose in (False,True):
        U,V = verify(transpose)
        assert len(U)==3 and not V
