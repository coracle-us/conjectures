"""Exact tests in the real frame of the rank-two triple. No dependencies.

Take p0,p1 two unit vectors with inner product -1/2 and p2=-p0-p1.
The basis is (e0, sqrt(1+w)p0, sqrt(1+w)p1) with e0 orthogonal to the plane.
Use matrix coordinates in this basis, so the Gram matrix G is not the identity.
The field element w is the larger root of w²+w+1=3s.
The coordinate matrices are similar to real symmetric ones. Use G*A for PSD.
No determinant, commutator or norm formula from the target proof is needed
to evaluate the matrices. The two radii are exact decimal rationals.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations
from dataclasses import dataclass
from collections import Counter
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
N = range(3)
def matrix(f):
    return [[f(i,j) for j in N] for i in N]
def prod(a,b):
    return matrix(lambda i,j: sum(a[i][k]*b[k][j] for k in N))
def difference(a,b):
    return matrix(lambda i,j: a[i][j]-b[i][j])
def trace(a):
    return sum(a[i][i] for i in N)
def determinant(a, subset=tuple(N)):
    out = 0
    for p in permutations(subset):
        val = (-1)**sum(p[i]>p[j] for i,j in combinations(range(len(p)),2))
        for row,col in zip(subset,p):
            val *= a[row][col]
        out += val
    return out
def squarefree(matrices):
    return sum(determinant([matrices[pi[i]][i] for i in N]) for pi in permutations(N))

def check(R):
    s = R**2/2
    assert Q(1,4) < s < 1
    @dataclass(frozen=True)
    class F:
        a: Q
        b: Q = Q()
        def __add__(x,y):
            y = lift(y)
            return F(x.a+y.a,x.b+y.b)
        __radd__ = __add__
        def __neg__(x):
            return F(-x.a,-x.b)
        def __sub__(x,y):
            return x+(-y)
        def __rsub__(x,y):
            return -x+y
        def __mul__(x,y):
            y = lift(y)
            return F(x.a*y.a+(3*s-1)*x.b*y.b,x.a*y.b+y.a*x.b-x.b*y.b)
        __rmul__ = __mul__
        def sign(x):
            # sign of 2*a-b + b*sqrt(12s-3)
            a,b=2*x.a-x.b,x.b
            if not b: return int(a>0)-int(a<0)
            if b<0: return -(-x).sign()
            if a>=0: return 1
            d=b*b*(12*s-3)-a*a
            return int(d>0)-int(d<0)
    def lift(y):
        return y if isinstance(y,F) else F(Q(y))
    w=F(Q(),Q(1))
    I=matrix(lambda i,j:lift(int(i==j)))
    P=[[1,Q(-1,2)],[Q(-1,2),1]]
    G=matrix(lambda i,j: I[i][j] if not i*j else (1+w)*P[i-1][j-1])
    def is_psd(a, positive=False):
        assert a==[list(t) for t in zip(*a)]
        for k in (1,2,3):
            for S in combinations(N,k):
                assert determinant(a,S).sign() >= int(positive)
    is_psd(G,True)
    rows=[]
    for v in ([1,0],[0,1],[-1,-1]):
        d=[sum(v[i]*P[i][j] for i in range(2)) for j in range(2)]
        def entry(i,j):
            if not i: return (1+w)*d[j-1] if j else lift(1)
            if not j: return lift(v[i-1])
            return (1-w)*int(i==j)+2*w*v[i-1]*d[j-1]
        A=matrix(lambda i,j:entry(i,j)*Q(1,3))
        assert trace(A)==lift(1) and determinant(A)==lift(0)
        is_psd(prod(G,A))
        rows.append(A)
    assert matrix(lambda i,j:sum(A[i][j] for A in rows))==I
    measured=lift(0)
    for A in rows:
        C=difference(A,matrix(lambda i,j:I[i][j]*Q(1,3)))
        measured+=trace(prod(C,C))
    assert measured==lift(R**2)
    value=squarefree(rows)
    assert value==lift(s)
    comms=[]
    for A,B in combinations(rows,2):
        C=difference(prod(A,B),prod(B,A))
        # The commutator is skew-adjoint in G. Its squared norm is -tr(C²).
        q=-trace(prod(C,C))
        assert (q-Q(1,1000000)).sign()>0
        assert (lift(16*s**3)-(9*value-2-3*s)*(9*value-2-3*s)-24*s*q).sign()>=0
        comms.append(q)
    assert len(set(comms))==1
    q=comms[0]
    print(f"R={R}  s={s}  D={value.a}  all three commutators squared={q.a} + ({q.b})*w > 1/1000000")

def orbit_tests():
    # Independent product-on-line expansion by rational convolution.
    def factors(vals):
        p=[1]
        for v in vals:
            p=[x*v+y for x,y in zip(p+[0],[0]+p)]
        return p
    def mean(vectors):
        return [Q(sum(c),len(vectors)) for c in zip(*vectors)]
    counts=Counter()
    for m in range(2,65):
        eps=Q(1,4*m*m)
        for k in range(2,m+1):
            U=[eps,-eps]+[Q()]*(k-2)
            a,b,c,d,e=mean([factors([u,u,u,-3*u]) for u in U])
            assert a<0 and b==d==0 and e==1
            counts["quartic"]+=1
            if k<m:
                U=[eps]+[Q()]*(k-1)
                mode="proper orbit"
            elif m>=4:
                U=[eps*(m-1)]+[-eps]*(m-1)
                mode="transitive"
            else: continue
            a,b,c,d=mean([factors([u,u,-2*u]) for u in U])
            assert d==1 and c==0 and -4*b**3-27*a**2<0
            counts[mode]+=1
    print("Witness checks by (variables, orbit size) for 2 through 64:",dict(counts))
if __name__=="__main__":
    if len(sys.argv)!=1: raise SystemExit("No options.")
    for R in (Q(9,10),Q(6,5)): check(R)
    orbit_tests()
    print("PASS")
