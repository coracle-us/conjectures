"""Odd p+4 bridge. Compute B_n exactly after integrating the odd variables."""
from math import factorial as fac, prod, comb
from functools import lru_cache
from itertools import product, permutations
from collections import defaultdict, Counter
import sys,time
clock=time.monotonic

def sign(mask1,mask2):
    return (-1)**sum(bin(mask2 & ((1<<i)-1)).count('1') for i in range(mask1.bit_length()) if mask1>>i & 1)
odds=[a for a in range(1,16) if bin(a).count('1')%2]
pairs=[3,12,5,10,9,6]   # sign of oriented pfaffian +,-,+
evens=pairs+[15]
# pack y,Y exponents in 5-bit slots
ev={a:1<<(5*i) for i,a in enumerate(evens)}
od={a:1<<i for i,a in enumerate(odds)}
@lru_cache(None)
def partitions(C):
    if not C:return ((),)
    return tuple((s,)+t for s in range(1,16) if s&C==s and s&(C&-C) for t in partitions(C^s))

def block(T):
    u,j,m,sg,used=0,0,1,1,0
    for b in sorted(T):
        sg*=sign(used,b);used|=b
        if b in od:j+=od[b]
        else:u+=ev[b]
        k=bin(b).count('1')
        m*=(-1)**(k-1)*fac(k-1)
    return j,u,sg,m

def build():
    S=Counter()
    for C in range(16):
        b=4-bin(C).count('1')
        for T in partitions(C):
            if 1 in T:continue
            j,u,sg,mu=block(T)
            for U in partitions(C):
                i,v,tg,_=block(U)
                S[j,i,u,v]-=(-1)**b*fac(b)*sg*tg*mu
    H={(u,v):z for (j,i,u,v),z in S.items() if j==i==0}
    hyp={(0,0):-24}
    for i in pairs:hyp[ev[i],ev[i]]=2
    Pf={ev[i]+ev[15-i]:sign(i,15-i) for i in pairs}
    for i,x in {ev[15]:6,**{j:-c for j,c in Pf.items()}}.items():
        for j,y in {ev[15]:1,**Pf}.items():hyp[i,j]=x*y
    assert H==hyp
    return {k:v for k,v in S.items() if k[0] or k[1]}

def unpack(x):return tuple((x>>(5*i))&31 for i in range(7))

def fermions(verbose=False):
    R=build()
    P={(0,0,0,0):1}
    def visit(l,r):
        for (j,i,u,v),z in R.items():
            if j&l or i&r:continue
            yield j|l,i|r,u,v,z*sign(l,j)*sign(r,i)
    @lru_cache(None)
    def neighbors(l,r):return list(visit(l,r))
    for d in range(9):
        G=Counter()
        for (l,r,u,v),c in P.items():
            if l==r and c:
                G[unpack(u),unpack(v)]+=c
        if verbose:print('degree',d,'states',len(P),'return',len(G),file=sys.stderr,flush=True)
        for (u,v),z in G.items():
            if z:
                assert z%fac(d)==0
                yield d,u,v,z//fac(d)
        if d==8:break
        Y=defaultdict(int)
        for (l,r,u,v),c in P.items():
            if c:
                for a,b,x,y,z in neighbors(l,r):
                    Y[a,b,u+x,v+y]+=c*z
        P={k:v for k,v in Y.items() if v}

def compress(verbose=False):
    # Return multiplicities by paired exponents (swap within each pair and between pairs).
    C=Counter()
    for d,u,v,z in fermions(verbose):
        a,b=u[-1],v[-1]
        delta=[u[i]-v[i] for i in (0,2,4)]
        if any(u[i+1]-v[i+1]!=delta[i//2] for i in (0,2,4)) or sum(delta)!=b-a:continue
        pat=tuple(sorted(tuple(sorted((u[i],u[i+1])))+(delta[i//2],) for i in (0,2,4)))
        C[d,a,b,pat]+=z*(-1 if delta[1]%2 else 1)
    return {k:v for k,v in C.items() if v}
if __name__=='__main__':
    t=clock()
    G=compress(True)
    print('types',len(G),'seconds',clock()-t)
    for k,v in list(G.items())[:16]: print(k,v)
