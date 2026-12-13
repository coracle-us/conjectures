#!/usr/bin/env python3
"""Exact strict box-SOS obstructions, for the active factors in pencils/STRICT.tex.

Uses the primary witness builder. The separate independent checks live under
audit/. All printed fractions are exact, including powers-of-two factors.
The real Hankel witness is V V^t for the scaled integer V used here.
For the complex box the positive test is (F V)(F V)*, unnormalized.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import prod
from hashlib import sha256
import json
import pencils

if not __debug__:
    raise ValueError("assertions must be enabled")


def transpose(A):
    return list(zip(*A))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mul(A,B):
    assert len(A[0])==len(B)
    cols=transpose(B)
    return [[dot(x,y) for y in cols] for x in A]


def trace(A):
    return sum(row[i] for i,row in enumerate(A))


def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def inverse(A):
    n=len(A)
    I=identity(n)
    M=[list(map(Q,x+y)) for x,y in zip(A,I)]
    for j in range(n):
        k=next(k for k in range(j,n) if M[k][j])
        M[j],M[k]=M[k],M[j]
        M[j]=[x/M[j][j] for x in M[j]]
        for i in range(n):
            if i!=j and M[i][j]:
                M[i]=[x-M[i][j]*y for x,y in zip(M[i],M[j])]
    N=[row[n:] for row in M]
    assert mul(N,A)==I
    return N


def linear(A,a,B,b):
    return [[a*x+b*y for x,y in zip(r,s)] for r,s in zip(A,B)]


def fourier_basis(ms):
    grid=pencils.box(ms)
    n=len(grid)
    # Split complex matrices into real and imaginary parts.
    flags=((1,0),(0,1),(-1,0),(0,-1))
    basis=[[pencils.cayley(m,p) for p in range(m+1)] for m in ms]
    real=[]
    imag=[]
    for p in grid:
        row=[]
        for q in grid:
            v=prod(B[i][j] for B,i,j in zip(basis,p,q))
            row.append(tuple(s*v for s in flags[sum(q)%4]))
        real.append([x for x,_ in row])
        imag.append([y for _,y in row])
    # Recover the congruence inverse without assuming any phase convention.
    # Column q has phase i^sum(q) times a real column.
    D=[[real[i][j]+imag[i][j] for j in range(n)] for i in range(n)]
    N=inverse(D)
    U=[[s if sum(grid[i])%2==0 else 0 for s in row] for i,row in enumerate(N)]
    V=[[-s if sum(grid[i])%2 else 0 for s in row] for i,row in enumerate(N)]
    assert linear(mul(U,real),1,mul(V,imag),-1)==identity(n)
    assert linear(mul(U,imag),1,mul(V,real),1)==[[0]*n for _ in range(n)]
    return U,V


def gaussian_congruence(ms,H):
    U,V=fourier_basis(ms)
    X,Y=mul(H,U),mul(H,V)
    Re=linear(mul(transpose(U),X),1,mul(transpose(V),Y),1)
    Im=linear(mul(transpose(U),Y),1,mul(transpose(V),X),-1)
    n=len(Re)
    assert all(Re[i][j]==Re[j][i] and Im[i][j]==-Im[j][i]
               for i in range(n) for j in range(n))
    grid=pencils.box(ms)
    f={}
    for i,p in enumerate(grid):
        for j,q in enumerate(grid):
            d=tuple(b-a for a,b in zip(p,q))
            x,y=f.get(d,(0,0))
            f[d]=x+Re[i][j],y+Im[i][j]
    return f


def matrix_strings(A):
    return [[str(y) for y in x] for x in A]


def witness(ms,z=None,full=False):
    r,idx=pencils.first(ms)
    if r is None:
        return {"degrees":ms,"first_rank":"infinity"}
    ds=tuple(ms[i] for i in idx)
    z=tuple(range(r)) if z is None else tuple(z)
    assert len(z)==r and len(set(z))==r
    G,L,k=pencils.data(ds,z)
    V=list(G.values())
    V0=[v for p,v in G.items() if p[0]<ds[0]]
    N=len(V)
    VV=mul(transpose(V),V)
    W=mul(V,transpose(V))
    inv=inverse(mul(transpose(V0),V0))
    P=linear(identity(N),1,mul(mul(V,inverse(VV)),transpose(V)),-1)
    assert trace(P)==N-r
    assert mul(P,V)==[[0]*r for _ in range(N)] and mul(P,P)==P
    tails=transpose([v for p,v in G.items() if p[0]==0])
    def defect(y):
        return abs(y[0]*y[-1]-y[1]*y[-2])
    d=min(Q(defect(y),dot(y,y)) for y in tails)
    assert d>0
    bound=max(abs(t) for t in z)
    separation=min(abs(t-u) for t in z for u in z if t!=u)
    K=4*(1+bound)*max(Q(1),Q(1,separation))
    B=2+8*K*K*trace(VV)*trace(inv)
    eta=d*d/(32*B)
    assert eta>0 and eta<1
    H=linear(P,1,identity(N),-eta)
    target=trace(mul(H,W))
    assert target==-eta*trace(W) and target<0
    f=gaussian_congruence(ds,H)
    # Read complex difference coefficients directly from the transformed factor.
    A=pencils.transform(ds,G)
    weights={}
    for p,x in A.items():
        for q,y in A.items():
            dx=tuple(a-b for a,b in zip(p,q))
            t=(sum(a*u+b*v for (a,b),(u,v) in zip(x,y)),
               sum(b*u-a*v for (a,b),(u,v) in zip(x,y)))
            assert weights.setdefault(dx,t)==t
    val=imag=0
    for difference,(a,b) in f.items():
        u,v=weights[difference]
        val+=a*u-b*v
        imag+=a*v+b*u
    assert (val,imag)==(target,0)
    assert len(f)==prod(2*m+1 for m in ds)
    # Fourier orientation and positivity are checked separately at sign points.
    floor=eta/(2**sum(ds))
    for phases in product((1,-1),repeat=len(ds)):
        terms=[(v,prod(w**(j%2) for w,j in zip(phases,diff))) for diff,v in f.items()]
        assert sum(x*s for (x,y),s in terms)>=floor
        assert sum(y*s for (x,y),s in terms)==0
    expansion=[[d,str(x),str(y)] for d,(x,y) in sorted(f.items())]
    out={"degrees":ms,"active_indices_zero_based":idx,"active_degrees":ds,
         "first_rank":r,"nodes":z,"tail_scale":L,"kappa":str(k),
         "normalized_defect":str(d),"K":str(K),"B":str(B),"eta":str(eta),
         "torus_lower_bound":str(floor),"unscaled_pairing":str(target),
         "fourier_digest":sha256(json.dumps(expansion).encode()).hexdigest()}
    if full:
        out.update(real_hankel_factor=V,real_hermitian_form=matrix_strings(H),
                   fourier_coefficients=expansion,
                   test_moments=sorted(weights.items()))
    return out


def suite():
    cases=[witness(ms) for ms in [(1,1,1),(2,1,1),(4,1,1),(2,2),(3,2),(2,4),
                                 (2,2,1,1),(1,7),(3,2,2),(1,7,1,2)]]
    cases.append(witness((2,3),[0,1,-3,5,-7,11,-13,20]))
    return cases


if __name__=="__main__":
    ps=ArgumentParser(description=__doc__)
    ps.add_argument("degrees",nargs="*",type=int)
    ps.add_argument("--nodes",nargs="+",type=int)
    ps.add_argument("--full",action="store_true")
    args=ps.parse_args()
    print(json.dumps(witness(tuple(args.degrees),args.nodes,args.full)
                     if args.degrees else suite(),indent=2,sort_keys=True))

