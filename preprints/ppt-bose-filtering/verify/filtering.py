#!/usr/bin/env python3
"""Exact checks for filtering/main.tex, including split-slot PPT of Tiles lifts."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from collections import defaultdict
from math import comb, lcm, prod
from hashlib import sha256
import json

if not __debug__:
    raise ValueError("Checks require assertions")

def psdrank(M):
    """Semidefinite test over Q by symmetric fraction-free elimination."""
    n=len(M)
    assert M==[list(z) for z in zip(*M)]
    common=lcm(*(Q(t).denominator for r in M for t in r))
    A=[[int(t*common) for t in r] for r in M]
    div=1
    rank=0
    while A:
        v=A[0]
        assert v[0]>=0, (n,rank,v[0])
        if v[0]==0:
            assert not any(v), (n,rank,v)
            A=[z[1:] for z in A[1:]]
            continue
        def update(z,j):
            x,r=divmod(z[j]*v[0]-z[0]*v[j],div)
            assert not r
            return x
        A=[[update(z,j) for j in range(1,len(v))] for z in A[1:]]
        div=v[0]
        rank+=1
    return rank

def scalar(u,a):
    return [x*a for x in u]

def add(u,v):
    return [(u[i] if i<len(u) else 0)+(v[i] if i<len(v) else 0)
            for i in range(max(len(u),len(v)))]

def poly(u,v):
    w=[0]*(len(u)+len(v)-1)
    for i,a in enumerate(u):
        for j,b in enumerate(v):
            w[i+j]+=a*b
    return w

def power(u,r):
    w=[1]
    for _ in range(r):
        w=poly(w,u)
    return w

def evalpoly(u,x):
    a=0
    for c in reversed(u):
        a=c+x*a
    return a

def bcoef(q):
    # Use the binomial expansion of sin(q theta) / sin(theta).
    # Keep a single factor of cos(theta) outside in even q.
    r=(q-1)%2
    u=[0]
    for j in range((q+1)//2):
        v=power([1,-1],(q-1-2*j)//2)
        u=add(u,[0]*j+scalar(v,(-1)**j*comb(q,2*j+1)))
    b=scalar(poly(poly(u,u),power([1,-1],r)),Q(1,q*q))
    assert len(b)==q and b[0]==1
    # Complement is cos^2(q theta), with the opposite parity.
    c=[0]
    for j in range(q//2+1):
        v=power([1,-1],(q-2*j)//2)
        c=add(c,[0]*j+scalar(v,(-1)**j*comb(q,2*j)))
    witness=poly(poly(c,c),power([1,-1],q%2))
    assert add(scalar([0]+b,q*q),witness)==[1]+[0]*q
    # 1-b is also a convex combination of sin^2(h theta).
    # Use |sum of q successive unit phasors|^2 / q^2.
    comp=[0]*q
    for h in range(1,q):
        comp=add(comp,scalar([0]+bcoef_cache(h),Q(4*(q-h)*h*h,q*q)))
    assert add(comp,b)==[1]+[0]*(q-1)
    return b

bcoef_cache=lru_cache(None)(bcoef)

def cutoffs():
    examples=[]
    grid=0
    for k in range(1,61):
        for r in (1,2,3,5,9):
            q=1+(k-1)//r
            b=bcoef_cache(q)
            one=add([1],scalar(b,-1))
            a=power(one,r)
            g=add([1],scalar(a,-1))
            assert all(x==0 for x in a[:r])
            assert len(g)<=k and q*r>=k and g[0]==1
            for t in (Q(0),Q(1,7),Q(5,9),Q(1)):
                y=evalpoly(g,t)
                assert 0<=y<=1 and t*y<=Q(r,q*q)<=Q(r**3,k*k)
                grid+=1
            if (k,r) in ((1,1),(2,5),(10,3),(17,5)):
                examples.append(dict(k=k,r=r,q=q,g=list(map(str,g))))
    return dict(profiles=300,scalar_tests=grid,examples=examples)

def interp(k):
    N=2*k-1
    d=k-1
    coeff=[Q(1)-Q(2*h,N) for h in range(k)]
    for h in range(1,k):
        assert sum(1 for s in range(h) for t in range(h) if (s-t)%N==0)==h
    for s,t in product(range(k),repeat=2):
        signed=sum((1 if s>=j else -1)*(1 if t>=j else -1) for j in range(1,k))
        assert Q(N-d+signed,N)==coeff[abs(s-t)]
    residual=[[coeff[abs(s-t)]-Q(N-d,N)
               -(Q((2*s-d)*(2*t-d),N*d) if d else 0)
               for s in range(k)] for t in range(k)]
    assert psdrank(residual)==max(0,k-2)
    assert N*d<=2*k*k and 2*(N-d)>=N

@lru_cache(None)
def occupations(k,old=False):
    N=2*k if old else 2*k-1
    b=[Q(N**4+2*N*N,3)]
    for t in range(1,k+1):
        diagonal=N*N if t==1 else Q(N*comb(2*t-4,t-2),4**(t-2))
        v=[0]*t+[diagonal]
        for h in range(t-1,-1,-1):
            v[h]=b[h]-v[h+1]
        b=v
    beta=k*k if old else k*k+Q(N*N+2,3)
    u=tuple(Q(x,N*N)+(beta if h==0 else 0) for h,x in enumerate(b))
    assert min(u)>0
    assert sum(comb(k,h)*u[h] for h in range(k+1))==beta+Q(N*N+2,3)<=4*k*k
    assert sum(comb(k-1,h-1)*u[h] for h in range(1,k+1))==1
    return u

def local(k):
    interp(k)
    c=occupations(k)
    blocks=0
    dimensions=0
    for p in range(k+1):
        q=k-p
        # Coefficients in the unnormalized occupation basis.
        for charge in range(-q,p+1):
            I=[(a,a-charge) for a in range(p+1) if 0<=a-charge<=q]
            W={(0,0):2*k*k,(1,0):1,(0,1):1,(1,1):Q(1,2*k*k)}
            A=[[c[a+d]-(Q(W.get((a,b),0),2) if (a,b)==(u,d) else 0)
                for u,d in I] for a,b in I]
            assert psdrank(A)==len(I)
            if charge in (-1,0,1):
                for sign in (-1,1):
                    def element(x,y):
                        R=int((x==y and sum(x)==1) or
                              {x,y}=={(0,0),(1,1)})
                        return (W.get(x,0) if x==y else 0)+sign*R
                    psdrank([[element(x,y) for y in I] for x in I])
            blocks+=1
            dimensions+=len(I)
            if charge==0 and p*q:
                # Removing the double occupation would make W+R indefinite.
                D=element(I[1],I[1])-W[I[1]]
                assert element(I[0],I[0])*D-element(I[0],I[1])**2<0
    return blocks,dimensions

def failed_trial():
    # k=3 split 1|2. Old W: weights 9 and 1/9 in charge zero.
    old=occupations(3,True)
    def determinant(h):
        return (old[0]-9*h)*(old[2]-h/9)-old[1]**2
    fail=determinant(Q(1,2))
    assert fail<0<determinant(Q(1,512))
    return str(fail)

def tile_atoms(d):
    e=((1,0,0),(0,1,0),(0,0,1))
    a=((1,0,0),(1,-1,0),(0,0,1),(0,1,-1),(1,1,1))
    b=(a[1],a[2],a[3],a[0],a[4])
    r=(1-d)/4
    s=r+d/9
    return ([(s,x,y) for x,y in product(e,repeat=2)]+
            [(-r,x,y) for x,y in zip(a,b)]),(s-r)/(s+r)

def ket(z,i,j):
    return Q(z[i]*z[j],sum(v*v for v in z))

def lifts(k,z):
    rows=list(product(range(4),repeat=k))  # zero = vacuum
    vals={}
    B=occupations(k)
    for u,v in product(rows,repeat=2):
        a=[i-1 for i in u if i]
        b=[i-1 for i in v if i]
        if len(a)!=len(b):
            continue
        w=prod(ket(z,x,y) for x,y in zip(a,b))
        if w:
            vals[u,v]=(B[len(a)]*w,w if len(a)==1 else 0,k*k if not a else 0)
    return vals

def tiles(k,l,d):
    table,eta=tile_atoms(d)
    a=Q(1,2**2)
    t=(2+4/(eta*a))/a
    aux=sorted(set(v for _,x,y in table for v in (x,y)))
    data={(h,z):lifts(h,z) for h,z in product(set((k,l)),aux)}
    M=defaultdict(Q)
    small=defaultdict(Q)
    for c,x,y in table:
        for (u,v),(b,p,f) in data[k,x].items():
            for (r,s),(e,q,h) in data[l,y].items():
                M[u+r,v+s]+=abs(c)*(eta*b*e+t*(f*e+h*b))+(c-eta*abs(c))*p*q
        for i,j,r,s in product(range(3),repeat=4):
            small[i,j,r,s]+=c*ket(x,i,r)*ket(y,j,s)
    rows=list(product(range(4),repeat=k+l))
    den=sum(M[u,u] for u in rows)
    assert den>0 and sum(small[i,j,i,j] for i,j in product(range(3),repeat=2))==1
    # Compute the successful marginal after tracing every extra physical slot.
    for i,j,r,s in product(range(3),repeat=4):
        check=sum(M.get(((i+1,)+a1+(j+1,)+b1,(r+1,)+a1+(s+1,)+b1),0)
                  for a1 in product(range(4),repeat=k-1)
                  for b1 in product(range(4),repeat=l-1))
        assert check==small[i,j,r,s]
    c0=Q(1,4**2+1+6*2*4*4**2)
    assert Q(1,den)>=c0*eta/(sum(abs(c) for c,_,_ in table)*k*k*l*l)
    assert min(M.values())<0

    def swap(u,i):
        v=list(u)
        v[i],v[i+1]=v[i+1],v[i]
        return tuple(v)
    for (u,v),x in M.items():
        assert M.get((v,u),0)==x
        for i in list(range(k-1))+list(range(k,k+l-1)):
            assert M.get((swap(u,i),v),0)==x
    ranks={}
    for mask in range(1<<(k+l)):
        bits=[(mask>>j)&1 for j in range(k+l)]
        def charge(u):
            return tuple(sum((1-2*bits[i])*bool(u[i]) for i in seg)
                         for seg in (range(k),range(k,k+l)))
        def twist(u,v):
            a,b=zip(*[(y,x) if bit else (x,y) for bit,x,y in zip(bits,u,v)])
            return a,b
        for (u,v),x in M.items():
            if x:
                r,s=twist(u,v)
                assert charge(r)==charge(s)
        blocks=defaultdict(list)
        for u in rows:
            blocks[charge(u)].append(u)
        rank=0
        for q in blocks.values():
            rank+=psdrank([[M.get(twist(u,v),0) for v in q] for u in q])
        tag=(sum(bits[:k]),sum(bits[k:]))
        assert ranks.setdefault(tag,rank)==rank
    assert ranks[0,0]<=comb(k+3,3)*comb(l+3,3)
    digest=sha256(('\n'.join(str((x,str(M[x]))) for x in sorted(M) if M[x])).encode()).hexdigest()
    return dict(k=k,l=l,white=str(d),margin=str(eta),trace=str(den),
                probability=str(1/den),sha256=digest,cuts=2**(k+l),
                ranks={str(u):r for u,r in ranks.items()})

def bank():
    # Test exact thinning of a heterogeneous bank at k=2,3,4.
    # A dyadic schedule avoids enormous denominators for long banks.
    # In each stage choose the same tau at half the desired new noise.
    checks=0
    for k in (2,3,4):
        constant=Q(1,3)
        e=Q(1)
        for _ in range(6):
            target=e/2
            trial=target/2
            p=constant*trial/(k*k)
            n=(2/p).__ceil__()
            failure=(1-p)**n
            after=trial+(e-trial)*failure
            assert after<=target
            thin=(target-after)/(1-after)
            assert 0<=thin<=1 and (1-thin)*after+thin==target
            e=target
            checks+=1
    return checks

def main():
    locals_=[local(k) for k in range(1,33)]
    print(json.dumps(dict(rule="all individual cuts, one vacuum per repeated site",
        failed_half=failed_trial(),cutoff=cutoffs(),local_cases=len(locals_),charge_blocks=sum(x for x,y in locals_),
        charge_rows=sum(y for x,y in locals_),bank_checks=bank(),
        tiles=[tiles(1,1,Q(1,4)),tiles(2,1,Q(1,9)),tiles(2,2,Q(1,1000))]),
        sort_keys=True,indent=2))
if __name__=="__main__":
    main()

