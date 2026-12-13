"""A four-coordinate obstruction. Standalone exact Laurent arithmetic in v.
Uses all adjacent cyclic identities, no character table. Python >= 3.9.
For each degree it checks the determinant product in both orders, then
checks that a fixed combination of their coordinates kills all traces.
"""
from collections import Counter, defaultdict
from itertools import permutations
import sys

assert __debug__
def plus(A,B,factor=1,shift=0):
    for k,x in B.items():
        A[k+shift]+=x*factor
        if A[k+shift]==0:del A[k+shift]
    return A

def times(A,B):
    C=Counter()
    for k,x in A.items():plus(C,B,x,k)
    return C
def sumq(*L):
    C=Counter()
    for k in L:plus(C,k)
    return C
def inv(w):return sum(x>y for i,x in enumerate(w) for y in w[i+1:])
def rs(w,i):return w[:i]+(w[i+1],w[i])+w[i+2:]
def ls(w,i):return tuple(i if x==i+1 else i+1 if x==i else x for x in w)
def perm(code,n):
    w=tuple(range(n))
    for c in code:w=rs(w,int(c)-1)
    assert inv(w)==len(code)
    return w

one=Counter({0:1})
v=Counter({1:1})
neg=Counter({0:-1})
d=Counter({1:1,-1:-1})

def ordered(w):
    # Deliberately pick the rightmost descent in lexicographic order.
    for t in range(len(w)-2,-1,-1):
        (j,l),(i,k)=w[t:t+2]
        if (j,l)<=(i,k):continue
        yield rs(w,t),v if (i==j or k==l) else one
        if i<j and k<l:yield w[:t]+((i,l),(j,k))+w[t+2:],d
        return

def product(n,reverse=False):
    ans=defaultdict(Counter)
    for s in permutations(range(n-1)):
        t=tuple(enumerate(s));r=((0,0),)
        pending=[(r+t if reverse else t+r,Counter({-inv(s):(-1)**inv(s)}))]
        while pending:
            w,a=pending.pop()
            steps=list(ordered(w))
            if not steps:plus(ans[tuple(z for i,z in w)],a)
            for t,b in steps:pending.append((t,times(a,b)))
    return {k:v for k,v in ans.items() if v}

def run(n):
    assert n>=5
    b=(0,)+tuple(range(n-1))
    A,B,C,D=keys=[tuple(b[i] for i in perm(code,n)) for code in ('4','34','2','24')]
    L={A:Counter({0:-1,1:-1}),B:Counter({1:-1,2:-1}),C:one,D:one}
    H=product(n)
    assert H==product(n,True)
    assert [H[k]for k in keys]==[Counter({-1:-1}),Counter({-2:1})]*2
    val=sumq(*(times(L[k],H[k]) for k in keys))
    assert val==Counter({-2:1,-1:-1})
    rhs=defaultdict(Counter)
    for w in permutations(range(n)):
        c=tuple(b[i]for i in w)
        if c[0]>c[1]:c=rs(c,0);weight=v
        else:weight=one
        if c in L:plus(rhs[w],times(weight,L[c]))
    assert len(rhs)==12
    # In the free module on permutation values of a trace, quotient by
    # f(s_i w) + [left descent]*d*f(w) = f(w s_i) + [right descent]*d*f(w).
    # Produce all local reductions needed for these 12 terms.
    parent={}
    for w in permutations(range(5)):
        w=w+tuple(range(5,n))
        for i in range(4):
            a,t=ls(w,i),rs(w,i)
            delta=(w[i]>w[i+1])-(w.index(i)>w.index(i+1))
            assert inv(a)-inv(t)==2*delta
            if delta==1:parent.setdefault(a,[]).append((t,w))
    # Verify the required trace equalities using two-term conjugations
    # and paired reductions of identical long terms.
    def equal(x,y):
        if x==y:return True
        seen={x};queue=[x]
        for z in queue:
            for i in range(4):
                w=ls(z,i);r=rs(w,i)
                if inv(r)==inv(z) and r not in seen:
                    seen.add(r);queue.append(r)
        return y in seen
    edges=[('21345','13245'),('12354','12435'),('12435','13245'),('21354','13254'),
           ('23145','13425'),('13425','12453'),
           ('34152','24513'),('23154','21453')]
    prov={}
    def fmt(s):return tuple(int(i)-1 for i in s)+tuple(range(5,n))
    for a,b0 in edges:
        a,b0=fmt(a),fmt(b0)
        assert any((equal(r,s) or (r,s) in prov) and equal(w,z)
                 for r in parent for u,w in parent[r] if u==a
                 for s in parent for t,z in parent[s] if t==b0)
        prov[(a,b0)]=prov[(b0,a)]=True
    big=defaultdict(Counter)
    for w,coef in rhs.items():
        if w in parent:
            t,u=parent[w][0]
            plus(big[t],coef);plus(big[u],times(d,coef))
        else:plus(big[w],coef)
    red=defaultdict(Counter)
    for w,coef in big.items():
        seen={w};queue=[w]
        for z in queue:
            for i in range(4):
                r=rs(ls(z,i),i)
                if inv(r)==inv(z) and r not in seen:seen.add(r);queue.append(r)
            for a,t in prov:
                if a==z and t not in seen:seen.add(t);queue.append(t)
        plus(red[min(seen)],coef)
    assert not any(red.values()),red
    print('degree',n,'support',len(H),'projection',[dict(H[k]) for k in keys],
          'trace terms',len(rhs),'trace remainder 0','target',dict(val))

if __name__=='__main__':
    for n in map(int,sys.argv[1:] or [5]):run(n)
