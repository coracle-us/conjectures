#!/usr/bin/env python3
"""Exact pair-separable decompositions along the Hildebrand tensor line.

The scalar t used here is the expectation of K_n. Pair indices are
zero based. With --terms every word on the remaining sites has a
conditional 4 by 4 matrix A + sign*B for each string of local outcomes,
where sign is the product of those outcomes. Add slack times the identity
on the singletons before dividing by the indicated normalization.
All numbers are integers or rational strings. Nonreal entries are pairs.
"""
import argparse
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from qubits import Z, table, psd
from width import sign_word


def check(ok,info):
    if not ok:
        raise ArithmeticError(info)


def eye(n):
    return table(n,lambda i,j:i==j and 1 or 0)


def add(*ts):
    return table(len(ts[0]),lambda i,j:sum((a[i][j] for a in ts),Z(0)))


def sc(c,a):
    return table(len(a),lambda i,j:a[i][j]*c)


def product2(a,b):
    return table(len(a),lambda i,j:sum((a[i][k]*b[k][j] for k in range(len(a))
                                      if a[i][k] and b[k][j]),Z(0)))


def mul(a,*ts):
    for b in ts:
        a=product2(a,b)
    return a


def tr(a):
    return sum((r[i] for i,r in enumerate(a)),Z(0))


def kp(a,b):
    return table(4,lambda i,j:a[i//2][j//2]*b[i%2][j%2])


def adj(a):
    return table(len(a),lambda i,j:a[j][i].star())


def output(a):
    return [[z.out() for z in r] for r in a]


Id=eye(4)
swap=table(4,lambda i,j:int(i==j//2+2*(j%2)))
P=sc(Q(1,2),add(Id,sc(-1,swap)))
T=add(Id,sc(-1,P))
ii=Z(0,1)
S=[eye(2),[[Z(0),Z(1)],[Z(1),Z(0)]],[[Z(0),-ii],[ii,Z(0)]],[[Z(1),Z(0)],[Z(0),Z(-1)]]]
W=[S[0]]+[sc(ii,s) for s in S[1:]]
AX=range(1,4)


def lab(i,j):
    if i==j:
        return 0 if i==0 else 1
    return 2 if i*j else 3


@cache
def core(i,j):
    u,v=W[i],W[j]
    delta=tr(mul(u,v)).real()/2
    c={(a,b):tr(mul(S[a],u,S[b],v)).real()/2 for a,b in product(AX,repeat=2)}
    B=add(*(sc(t,kp(S[a],S[b])) for (a,b),t in c.items()))
    C=sc(Q(1,2),add(B,sc(delta,Id)))
    uf=mul(kp(u,v),swap)
    check(add(uf,adj(uf))==sc(2,C) and mul(uf,adj(uf))==Id,'flip formula')
    check(all(psd(add(Id,sc(e,C)))>=0 for e in (1,-1)),'dual endpoints')
    # Coefficients of x², xy, y² in Tr(B R C R).
    A=lab(i,j)
    got=(tr(mul(B,P,C,P)),tr(mul(B,P,C,T))+tr(mul(B,T,C,P)),tr(mul(B,T,C,T)))
    target=[(3,0,3),(1,0,5),(0,0,4),(0,4,0)][A]
    check(tuple(g.real()for g in got)==target,'dual contraction')
    return B,c,delta


@cache
def block(i,j,z):
    check(z>0,'z')
    B,c,d=core(i,j)
    k=lab(i,j)
    if k<2:
        A=sc(Q(1,2),add(sc(3,Id),sc(-d,B)))
    elif k==2:
        A=sc(Q(1,2),mul(B,B))
    else:
        A=add(sc(2*z,P),sc(1/(2*z),mul(T,B,B,T)))
        check(mul(P,B,P)==mul(T,B,T)==sc(0,Id),'off diagonal')
        check(mul(P,B,B,P)==sc(4,P) and mul(B,B,B)==sc(4,B),'scaled coupling')
    for e in (-1,1):
        check(psd(add(A,sc(e,B)))>=0,'conditional block')
    return A


def check_rows(z):
    expected=[(3,1),(1,Q(5,3)),(0,Q(4,3)),(2*z,2/(3*z))]
    for k,(x,y) in enumerate(expected):
        matrices=[block(i,j,z)for i,j in product(range(4),repeat=2) if lab(i,j)==k]
        for A in matrices:
            check(tr(mul(A,P)).real()==x and tr(mul(A,T)).real()==3*y,'two traces')
        check(add(*matrices)==sc(len(matrices),add(sc(x,P),sc(y,T))),'row average')


def count(k):
    return ((3**k+3*(-1)**k)//4,(3**k-(-1)**k)//4)


def threshold(n,p,q):
    check(type(n)==type(p)==type(q)==int and n>=3 and 0<=p<q<n,'need n >= 3 and 0 <= p < q < n')
    m=n-2
    g=q-p-1
    h=m-g
    U,mult=count(m)
    V=3*mult
    b=3*count(g)[1]*count(h)[1]
    rows=[U-b,b,2*b,V-2*b]
    check(rows[0]==count(g)[0]*count(h)[0] and min(rows)>=0,'multiplicities')
    a,c,d=3*U-2*b,V-2*b,U+10*b//3
    N=count(n)[0]
    check(N==3*U+2*V,'completions')
    check(V>=2*U and (V>=3*U if m%2 else V<=3*U),'ratios')
    z=Q(1,2)if m%2 else Q(5,12)
    x,y=a+2*c*z,d+2*c/(3*z)
    L=Q(2*N,3)
    check(x<=L and y<=L,'rational decomposition')
    # L I - L(b) is positive definite, even if a selected slack is zero.
    check(a<L and d<L and 3*(L-a)*(L-d)>4*c*c,'strictness')
    return dict(n=n,pair=[p,q],arcs=[g,h],N=N,counts=rows,
                threshold='N / (center + sqrt(radicand))',center=str(Q(a+d,2)),
                radicand=str(Q((a-d)**2,4)+Q(4*c*c,3)),z=str(z),t='3/2',
                normalization=str(L*(2**n)),slack_singlet=str(L-x),slack_triplet=str(L-y))


@cache
def axis(a,b):
    h=mul(W[a],W[b])
    matches=[(i,s) for i in range(4) for s in (-1,1) if sc(s,W[i])==h]
    check(len(matches)==1,'Pauli reduction')
    return matches[0]


def word(w):
    k,s=0,1
    for i in w:
        k,eps=axis(k,i)
        s*=eps
    return k,s


def decompose(n,p,q,export=False):
    data=threshold(n,p,q)
    z=Q(data['z'])
    m=n-2
    rest=list(range(p+1,q))+list(range(q+1,n))+list(range(p))
    g=q-p-1
    eps=(-1)**((n-1)//2)
    cnt=[0]*4
    total=sc(0,Id)
    terms=[]
    for w in product(AX,repeat=m):
        i,r=word(w[:g])
        j,s=word(w[g:])
        cnt[lab(i,j)]+=1
        A=block(i,j,z)
        B,C,_=core(i,j)
        B=sc(eps*r*s,B)
        total=add(total,A)
        v=['?']*n
        for u,k in zip(rest,w,strict=True):
            v[u]=' XYZ'[k]
        for (a,b),coef in C.items():
            v[p]=' XYZ'[a]
            v[q]=' XYZ'[b]
            check(sign_word(''.join(v))==eps*r*s*coef,'expanded full coefficient')
        if export:
            terms.append(dict(axes=''.join(' XYZ'[k]for k in w),A=output(A),B=output(B)))
    check(cnt==data['counts'],'counts')
    slack=add(sc(Q(data['slack_singlet']),P),sc(Q(data['slack_triplet']),T))
    check(psd(slack)>=0 and add(slack,total)==sc(Q(2*data['N'],3),Id),'slack')
    if export:
        data.update(remaining_sites=rest,terms=terms,slack=output(slack))
    return data


def support_constraints(n):
    """Which Pauli coordinates can survive the zero and derivative tests?

    The four axis symbols index the Klein group with operation xor.
    At each full zero-sum word there are n*2 transverse derivatives.
    Taking all sign Fourier coefficients allows each unaffected slot
    to be its old symbol or identity, independently.
    """
    size=4**n
    fixed=set()
    killed=set()
    for w in product(AX,repeat=n):
        total=0
        for a in w:
            total ^= a
        if total:
            continue
        fixed.add(w)
        for j in range(n):
            opts=[(0,b) for b in w]
            opts[j]=tuple(b for b in AX if b!=w[j])
            killed.update(product(*opts))
    check(len(fixed)==count(n)[0] and fixed.isdisjoint(killed),'tangent consistency')
    free=set(product(range(4),repeat=n)).difference(fixed,killed)
    exceptional={(0,)*n}
    if n%2:
        exceptional.update((a,)*n for a in AX)
    check(free==exceptional,'residual pure words')
    c,s=Q(3,5),Q(4,5)
    det=c**(n-1)*s*(-s)**(n-2)*c**2-c**(n-2)*s**2*(-s)**(n-1)*c
    check(det==(-1)**(n-2)*(c*s)**(n-1)!=0,'rotation determinant')
    return dict(n=n,axis_rank=size-len(free),rotated_rank=size-1)


def suite():
    for z in map(Q,('1/2','5/12','3/4','9')):
        check_rows(z)
    for m in range(129):
        U,M=count(m)
        check(count(m+1)==(3*M,U+2*M),'recursion')
    for n in range(3,67):
        for g in range(n-1):
            threshold(n,0,g+1)
    cases=[]
    for n in range(3,8):
        for g in range(n-1):
            cases.append(decompose(n,0,g+1))
    return dict(all_tables=16,thresholds_through=66,coefficient_checks=cases,
                exposures=[support_constraints(n) for n in range(3,8)])


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('n',type=int,nargs='?')
    cli.add_argument('--pair',nargs=2,type=int,default=(0,1))
    cli.add_argument('--terms',action='store_true')
    opt=cli.parse_args()
    obj=suite() if opt.n is None else (decompose(opt.n,*opt.pair,True)
        if opt.terms else threshold(opt.n,*opt.pair))
    print(json.dumps(obj,indent=2,sort_keys=True))
