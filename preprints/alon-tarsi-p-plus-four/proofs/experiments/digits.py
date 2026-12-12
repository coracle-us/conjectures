"""Compute proposed odd-order residues from the two-polynomial reduction.
Requires Python 3.9 or later. Uses only integers and no external modules.
"""
from math import factorial
import sys

A=[1,-5,-16,192,-1216,4880,-13120,23296,3072,-92160,221184]
B=[2,-28,106,371,-6304,41564,-185152,600848,-1393280,1896256,317440,-7782400,16908288,-17104896,7077888]
def mul(*args):
    z=[1]
    for b in args:
        a=z
        z=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[i+j]+=x*y
    return z

def coeffs(N,mod=0):
    # E=sum_{m>=0} m! (-t/G)^m. The defining differential equation follows from
    # F(z) = 1 + z F(z) + z^2 F'(z) after z=-t/G is substituted.
    h=[1,-2]; q=[1,-6]
    G=mul(h,h,q); M=[(1-i)*g for i,g in enumerate(G)]
    L=G[:];L[1]+=1
    L=mul(L,M); R=mul(G,M)
    F=[]
    for j in range(N+4):
        w=R[j] if j<len(R) else 0
        w-=sum(F[j-i]*L[i] for i in range(1,min(j+1,len(L))))
        w-=sum(F[j-1-i]*(j-1-i)*G[i] for i in range(min(j,len(G))))
        F.append(w%mod if mod else w)
    # C = (1+2t) (2 A(t) (1-2t)^4 E - B(t)) / ((1-2t)^6 (1-6t)).
    P=mul([2,4],A,h,h,h,h,F)
    for j,c in enumerate(mul([1,2],B)):P[j]-=c
    D=mul(*([h]*6+[q]))
    for j in range(N+4):
        P[j]-=sum(D[i]*P[j-i] for i in range(1,min(j+1,len(D))))
        if mod:P[j]%=mod
    assert P[:3]==[0,0,0]
    return P[3:N+4]

def compute_B(N,P,mod=0):
    # B_N = N![t^N] exp(-24t) P(t).
    acc=0
    a=1
    for j in range(N+1):
        acc=-24*acc+a*P[j]
        a*=N-j
        if mod:
            a%=mod;acc%=mod
    return acc

def digit(p,P=None):
    assert p>=5
    n=p+4
    u=compute_B(n,P if P is not None else coeffs(n,p*p),p*p)
    assert u%p==0
    b=u//p
    return b,((-1 if n%4==3 else 1)*pow(96,-1,p)*b)%p

def primes(M):
    xs=bytearray([1])*(M+1)
    for p in range(2,M+1):
        if xs[p]:
            yield p
            if p*p<=M: xs[p*p:M+1:p]=bytes((M-p*p)//p+1)

def main(M):
    # Exact coefficients through M+4 can be shared by all p.
    P=coeffs(M+4)
    print("p n B_n/p%p AT(n)/p%p AT(n)%p^2")
    bad=[]
    count=0
    for p in primes(M):
        if p<5:continue
        count+=1
        b,d=digit(p,P)
        if p<=89 or not d:print(p,p+4,b,d,d*p)
        if not d:bad.append(p)
        if p in [5,7,11,47,53,61,73,89]:
            assert d=={5:4,7:0,11:2,47:20,53:44,61:12,73:51,89:20}[p]
            assert (b,d)==digit(p)
    print("tested",count,"primes through",M,"zero digits for",bad)
if __name__=='__main__': main(int(sys.argv[1]) if len(sys.argv)>1 else 89)

