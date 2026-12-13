"""Exact tests of the two-mark theorem, for Python 3.10+ in normal mode."""
from itertools import combinations,product
from math import prod
from random import Random

def bits(m):
    while m:
        yield m&-m
        m^=m&-m

def families(n,r):
    cand=[sum(1<<j for j in A) for A in combinations(range(n),r)]
    idx={m:1<<i for i,m in enumerate(cand)}
    # For each basis A and element x, the allowed replacements in an arbitrary
    # nonempty family have to hit every basis excluding x.
    desc={}
    for A,a in idx.items():
        desc[a]=[]
        for x in bits(A):
            other=sum(b for B,b in idx.items() if not x&B)
            choices=[(idx[A^x^y],sum(b for B,b in idx.items() if y&B)) for y in bits((1<<n)-1-A)]
            desc[a].append((other,choices))
    def good(m):
        for a in bits(m):
            for mask,choices in desc[a]:
                for y,covered in choices:
                    if y&m: mask &= ~covered
                if m&mask:return False
        return True
    for m in range(1,1<<len(cand)):
        if good(m): yield frozenset(cand[a.bit_length()-1] for a in bits(m))

def valid(L):
    assert L and len({b.bit_count() for b in L})==1
    assert all(any(u^i^j in L for j in bits(v&~u)) for u in L for v in L for i in bits(u&~v))

def sig(L,e,f,A):
    b=[0]*5
    m=lambda u:prod(A[i] for i in bits(u))
    d=g=h=0
    for u in L:
        c=int(bool(u&e))+2*int(bool(u&f))
        b[c]+=m(u&~(e|f))
        if c==1 and u^e^f in L:b[4]+=m(u^e)
        if c==2 and u^e^f in L:g+=m(u)
        if c==1 and u^e^f in L:h+=m(u)
        d+=m(u)
    s,p,q,i,w=b
    R=p*q;T=s*i
    a,bx=A[e],A[f]
    assert d==s+a*p+bx*q+a*bx*i
    assert (h,g)==(a*w,bx*w)
    assert 4*((T-R)*a*bx)**2<=g*h*d*d
    assert R+T<=w*w or (R+T-w*w)**2<=4*R*T
    assert (p-w)*(q-w)<=T and min(p,q)>=w
    return tuple(b)
def join(A,k,B):
    rows=[(a&~2)|((b&~1)<<k) for a in A for b in B if bool(a&2)!=bool(b&1)]
    assert len(set(rows))==len(rows)
    return set(rows)
def transfer(X,Y):
    s,p,q,i,w=X
    a,b,c,d,e=Y
    return (s*b+q*a,p*b+i*a,s*d+q*c,p*d+i*c,w*e)
def run():
    g=Random(51434)
    pool=[];count=ties=0
    for n in range(2,7):
        ct=0
        for r in range(n+1):
            for A in families(n,r):
                ct+=1
                for e,f in combinations((1<<j for j in range(n)),2):
                    for wt in (0,1):
                        weights={1<<j:(g.randrange(1,8) if wt else 1) for j in range(n)}
                        s,p,q,i,w=sig(A,e,f,weights)
                        ties+=s*i*p*q>0 and w>0 and (p*q+s*i-w*w)**2==4*p*q*s*i
                        count+=1
                if n<=5 and set(a&3 for a in A)=={0,1,2,3}:
                    pool.append((n,A))
        print(n,ct,count,'positive overlap, all cells positive, ties',ties,flush=True)
    cases=bases=0
    for (n,A),(k,B) in product(pool,repeat=2):
        H=join(A,n,B)
        valid(H)
        w={1<<j:g.randrange(1,8) for j in range(n+k)}
        v={1<<j:w[1<<(j+n)] for j in range(k)}
        assert sig(H,1,2<<n,w)==transfer(sig(A,1,2,w),sig(B,1,2,v))
        cases+=1; bases+=len(H)
    print('positive marked diagrams on <=5 labels (fixed pair)',len(pool))
    print('products checked',cases,'total distinct bases counting each product separately',bases)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Tests require assertions. Use Python without -O.')
    run()

