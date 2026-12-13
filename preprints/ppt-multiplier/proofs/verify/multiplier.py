#!/usr/bin/env python3
"""Exact small checks for PPT multiplication and the stochastic conversion.

No rank is estimated by singular-value truncation. Product filters are tested
with Gaussian integer entries to distinguish full transpose from no transpose.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
import json


def need(condition,*context):
    if not condition:
        raise ArithmeticError(str(context))


def sector_data(a,s):
    b=a*s
    end=Q(1,a*b+b-a)
    # J is the sum of the s normalized Bell projectors, whose disjoint
    # support coordinates are (x,ha+x). Sum their marginals entrywise.
    tr_a={}
    tr_b={}
    for h,x,y in product(range(s),range(a),range(a)):
        j=h*a+x
        k=h*a+y
        if x==y:
            tr_a[j,k]=tr_a.get((j,k),0)+Q(1,a)
        if j==k:
            tr_b[x,y]=tr_b.get((x,y),0)+Q(1,a)
    need(tr_a=={(i,i):Q(1,a) for i in range(b)})
    need(tr_b=={(i,i):Q(s,a) for i in range(a)})
    need(end<=Q(1,a*a))
    rows=[]
    for p in (end,end/2,end/1003):
        spectrum=[]
        for i,j in product((-1,1),repeat=2):
            y=((1-p)/((a+i)*(b+j))+p*i*j)/(a*b)
            mult=a*(a+i)*b*(b+j)//4
            spectrum.append((y,mult))
        need(sum(v*m for v,m in spectrum)==1)
        need(min(v for v,m in spectrum)>=0)
        need((p==end)==(min(v for v,m in spectrum)==0))
        weights=[p*a,p*(b-a),p*(a*b-a),1-p/end]
        pts=[(1,1,1),(0,1,0),(0,0,1),(0,0,0)]
        need(min(weights)>=0 and sum(weights)==1)
        need([sum(u*v for u,v in zip(col,weights)) for col in zip(*pts)]==[p*a,p*b,p*a*b])
        # Pure Schmidt rank 2 vector |11>|22>+|22>|11>. Each individual
        # swap sends it to orthogonal support; their product fixes it.
        words={(0,0,1,1),(1,1,0,0)}
        for mask,expectation in ((1,0),(2,0),(3,1)):
            result={(i if not mask&1 else k,j if not mask&2 else l,
                     k if not mask&1 else i,l if not mask&2 else j) for i,j,k,l in words}
            need(len(result & words)==2*expectation)
        rows.append(dict(p=str(p),PT=[[str(v),m] for v,m in spectrum],
                         success=[str(p**n) for n in range(1,5)],
                         three_tests=[str(p*a),str(p*b),str(p*a*b)]))
    return rows


def success_direct(a,s):
    # Bell measurements in arbitrary local Weyl bases, sharing a P_a seed.
    # The two accepted labels are conjugate phases and equal shifts.
    b=a*s
    p=Q(1,a*b+b-a)
    accepted=0
    good=bad=0
    for u,v,x,y in product(range(a),repeat=4):
        # Effective joint contraction on the first resource pair:
        # <i,j| mapped from l -> l+u, l+x. The normalized trace
        # test sees a geometric sum of the exponents (v+y) l.
        pairs=[((l+u)%a,(l+x)%a,(v+y)*l%a) for l in range(a)]
        if u==x and (v+y)%a==0:
            need(sorted(pairs)==[(i,i,0) for i in range(a)])
            accepted+=1
            yes,no=Q(1,a*a),Q(0)
        else:
            if u==x:
                phases=[w for i,j,w in pairs]
                # Multiplication by a nontrivial character permutes the
                # terms and multiplies their sum by a root !=1.
                need(sorted(phases)==sorted((e+v+y)%a for e in phases))
            else:
                need(all(i!=j for i,j,w in pairs))
            yes,no=Q(0),Q(1,a*a*(a*a-1))
        good+=yes
        bad+=no
    need(good==bad==1 and accepted==a*a)
    need(accepted*Q(1,a*a)*p==p)
    return dict(a=a,s=s,accepted=accepted,one_branch=str(p/(a*a)),all_branches=str(p))


def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c


def bar(x):
    return x[0],-x[1]


def add(items):
    a=b=0
    for x,y in items:
        a+=x
        b+=y
    return a,b


def filters():
    # Compare <x|W x rho|x> with tr W L(P_l x rho^T)L*.
    # Use unnormalized arrays, cancelling the scalar l on both sides.
    rng=Random(7493)
    def sample():
        return rng.randint(-3,3),rng.randint(-3,3)
    tests=failures=0
    for p,q,m,n,l in [(2,2,2,2,1),(2,3,2,2,2),(3,2,3,2,3),(2,2,2,4,2)]:
        X=list(product(range(p),range(q)))
        A=list(product(range(m),range(n)))
        for trial in range(5):
            C={i:sample() for i in product(range(p),range(l),range(m))}
            E={i:sample() for i in product(range(q),range(l),range(n))}
            g={u:sample() for u in A}
            H={(i,j):sample() for i,j in product(X,repeat=2)}
            W={(i,j):add([H[i,j],bar(H[j,i])]) for i,j in product(X,repeat=2)}
            z={((x,y),(i,j)):add(mul(C[x,h,i],E[y,h,j]) for h in range(l))
               for (x,y),(i,j) in product(X,A)}
            def score(conj):
                L={x:add(mul(bar(g[i]) if conj else g[i],z[x,i]) for i in A) for x in X}
                return add(mul(mul(bar(L[x]),W[x,y]),L[y]) for x,y in product(X,repeat=2))
            direct=add(mul(mul(bar(z[x,i]),W[x,y]),mul(mul(g[i],bar(g[j])),z[y,j]))
                       for x,y in product(X,repeat=2) for i,j in product(A,repeat=2))
            need(direct==score(True) and direct[1]==0)
            failures+=int(direct!=score(False))
            tests+=1
    need(failures>0)
    return dict(cases=tests,wrong_transpose_disagrees=failures)


def werner():
    tests=0
    for d in range(3,101):
        # Parameter alpha=d/(k-1) places the last zero at rank k-1.
        for k in range(2,d+1):
            alpha=Q(d,k-1)
            need(1-alpha*(k-1)/d==0 and 1-alpha*k/d<0)
            s=(k+1)//2
            need(2*s>=k and 2*(s-1)<k)
            for m in (2,3,5,7):
                j=0
                while 2*m**j<k:
                    j+=1
                need((1-alpha*min(d,2*m**j)/d)<0)
                if j:
                    need((1-alpha*min(d,2*m**(j-1))/d)>=0)
                tests+=1
    return tests


def main():
    data=[sector_data(a,s) for a in range(2,14) for s in range(2,18)]
    rows=[success_direct(a,s) for a in range(2,9) for s in (2,3,5)]
    print(json.dumps(dict(frames=len(data),a2_s2=data[0],teleport=rows,
                        contraction=filters(),werner_power_tests=werner()),indent=2,sort_keys=True))


if __name__=="__main__":
    main()

