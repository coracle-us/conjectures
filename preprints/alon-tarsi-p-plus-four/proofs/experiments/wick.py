"""Independent exact-cover and covariance computation for the 4-slot problem.
Work with G(t,a,b)=exp(-24t+6ab) N(t,ab)/((1-2t)^2+ab)^9.
Then B_n = n![z^n] sum_k k! z^k [a^k b^k] G(z,a,b).
Uses no floating point.
"""
from dag import *
from math import comb, factorial
from functools import lru_cache

@lru_cache(None)
def wick(u,v):
    # result K^h A^a B^b D^d denominating a D for each y Wick pair
    if not any(u+v):return {(0,0,0,0):1}
    i=next((i for i,j in enumerate(u+v) if j))
    e=list(u+v)
    e[i]-=1
    ans=Counter()
    def take(j,h,a,b,d,s):
        if j!=-1:
            if not e[j]:return
            s*=e[j]
            e[j]-=1
        for (H,A,B,D),z in wick(tuple(e[:7]),tuple(e[7:])).items():
            ans[(h+H),(a+A),(b+B),(d+D)]+=s*z
        if j!=-1:e[j]+=1
    if i in (6,13):
        take((i+7)%14,0,0,0,0,1)
        take(-1,0,1 if i==13 else 0,1 if i==6 else 0,0,6 if i==13 else 1)
    else:
        take((i+7)%14,1,0,0,1,1)
        s=1 if i%7//2!=1 else -1
        if i<7:take(i^1,0,0,1,1,s)
        else:take(7+((i-7)^1),0,1,0,1,-s)
    return dict(ans)

def numerator(verbose=False):
    W=tryorder(ordering,0,verbose)[0]
    C=Counter()
    for w,z in W.items():
        k=w&7
        u,v=unpack(w>>3),unpack(w>>38)
        for (h,a,b,d),q in wick(u,v).items():
            assert a==b and d<=6
            C[k,h,a,6-d]+=z*q
    C={k:v for k,v in C.items() if v}
    if verbose:print("Wick",wick.cache_info(),"terms",len(C))
    N=Counter()
    for (k,h,a,r),z in C.items():
        for i in range(r+1):
            b=a+i
            y=h+2*(r-i)
            for j in range(y+1):
                N[k+j,b]+=z*comb(r,i)*comb(y,j)*(-2)**j
    return {k:v for k,v in N.items() if v},C
def multiply(A,B):
    D=Counter()
    for (i,j),x in A.items():
        for (k,l),y in B.items():D[i+k,j+l]+=x*y
    return {k:v for k,v in D.items() if v}
def exact(M,N):
    # First divide N by D nine times (no exponential)
    Q=Counter(N)
    for _ in range(9):
        Y=Counter()
        for k in range(M+1):
            for n in range(M+1-k):
                Y[n,k]=Q[n,k]+4*Y[n-1,k]-4*Y[n-2,k]-Y[n,k-1]
        Q=Y
    B=[]
    # λ^k = (ab)^k. Transform λ^k*exp(6λ) -> k! t^k / (1-6t)^(k+1)
    P=[0]*(M+1)
    for (n,k),v in Q.items():
        val=v*factorial(k)
        for j in range(M+1-k-n):
            P[n+k+j]+=val*comb(j+k,k)*6**j
    for m in range(M+1):
        B.append(sum(comb(m,i)*factorial(i)*P[i]*(-24)**(m-i) for i in range(m+1)))
    return B
if __name__=="__main__":
    import digits
    N,C=numerator(True)
    print(len(N))
    for j in range(10): print(j,[N.get((i,j),0) for i in range(20)])
    H=[1,-2]
    D={(0,0):1,(1,0):-4,(2,0):4,(0,1):1}
    def div(D,m=20):
        Y=Counter()
        for j in range(m):
            for i in range(m):Y[i,j]=D.get((i,j),0)+4*Y[i-1,j]-4*Y[i-2,j]-Y[i,j-1]
        return {k:v for k,v in Y.items() if v}
    V=N
    for j in range(5):V=div(V,25);print("div",j+1,len(V),max(V))
    M=int(sys.argv[1]) if len(sys.argv)>1 else 100
    cp=digits.coeffs(M)
    B=exact(M,N)
    for i in range(M+1):assert B[i]==digits.compute_B(i,cp),(i,B[i],digits.compute_B(i,cp))
    print("exact up to",M,B[:10])
    for p in [47,53,61,73,89]:
        if p+4<=M:print(p,B[p+4]%(p*p),B[p+4]//p%p)
