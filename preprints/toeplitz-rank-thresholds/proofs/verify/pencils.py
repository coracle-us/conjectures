#!/usr/bin/env python3
"""First rank of failure for a rectangular trigonometric moment problem.

With no arguments run the regression suite. Otherwise enter positive degrees.
With --moments output every complex coefficient (exponential in box dimension).
The diagonal of the output is one, so divide by box cardinality for trace one.
Exact integer and rational calculations. The proof is in pencils/main.tex.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod, lcm, gcd
import json

if not __debug__:
    raise ValueError("assertions must be enabled")


def box(ms):
    return list(product(*(range(d+1) for d in ms)))


def bounds(ms):
    # Coordinate indices, including equal degrees, must be distinct.
    pairs = [(2*(ms[i]+ms[j])-2, (i,j))
             for i,j in combinations(range(len(ms)),2) if min(ms[i],ms[j]) >= 2]
    triples = [(2*sum(ms[i] for i in t)-2,t)
               for t in combinations(range(len(ms)),3)]
    return sorted(pairs+triples)


def first(ms):
    assert all(type(x) is int and x >= 1 for x in ms)
    c = bounds(ms)
    if not c:
        return None,()
    r,idx=c[0]
    if len(idx)==3:
        idx=tuple(sorted(idx,key=lambda i:-ms[i]))
        assert ms[idx[1]]==ms[idx[2]]==1
    return r,idx


def determinant_pivots(rows):
    """First independent integer rows. No modular assumption about pivots."""
    base=[]
    pivots=[]
    for i,v in enumerate(rows):
        v=list(v)
        for p,w in base:
            if v[p]:
                v=[w[p]*a-v[p]*b for a,b in zip(v,w)]
                g=gcd(*v)
                if g>1:
                    v=[x//g for x in v]
        if any(v):
            p=next(j for j,x in enumerate(v) if x)
            base.append((p,v))
            pivots.append(i)
            if len(base)==len(v):
                break
    return pivots


def data(ds,nodes):
    a,b=ds[:2]
    t=len(ds)==3
    r=len(nodes)
    assert len(set(nodes))==r and all(type(x) is int for x in nodes)
    c=[Q(1,prod(x-y for y in nodes if y!=x)) for x in nodes]
    assert all(sum(v*x**p for x,v in zip(nodes,c))==int(p==r-1) for p in range(r))
    if t:
        assert ds==(a,1,1) and r==2*a+2
        kappa=1
        tails=[[1,x**a,x**(a+1),x**(2*a+1)+v] for x,v in zip(nodes,c)]
        assert sum(v*y[3] for v,y in zip(c,tails))==1+sum(v*v for v in c)
    else:
        assert min(a,b)>=2 and r==2*a+2*b-2
        kappa=1+max(abs(x)**(2*b)/abs(v) for x,v in zip(nodes,c))
        tails=[[x**(2*j) for j in range(b)]+[x**(2*b)+kappa*v]
               for x,v in zip(nodes,c)]
        assert all(v*y[-1]>0 for v,y in zip(c,tails))
    L=lcm(*(v.denominator for y in tails for v in y))
    tails=[[int(v*L) for v in y] for y in tails]
    for v,y in zip(c,tails):
        defect=y[0]*y[-1]-(y[1]*y[2] if t else y[1]*y[b-1])
        assert defect==kappa*L*L*v and defect!=0
    G={(p,)+w:tuple(x**p*y[j] for x,y in zip(nodes,tails))
       for p in range(a+1) for j,w in enumerate(box(ds[1:]))}
    return G,L,kappa


def cayley(d,p):
    # Coefficient of z^q in (1-iz)^(d-p) (1+iz)^p, without i^q.
    return [sum((-1)**k*comb(d-p,k)*comb(p,q-k)
                for k in range(max(0,q-p),min(q,d-p)+1)) for q in range(d+1)]


def transform(ms,G):
    """Product substitution with integer real and imaginary parts."""
    A={w:[(x,0) for x in row] for w,row in G.items()}
    for i,d in enumerate(ms):
        coeff=[cayley(d,p) for p in range(d+1)]
        B={}
        for w in A:
            cols=[A[w[:i]+(q,)+w[i+1:]] for q in range(d+1)]
            row=[]
            for entry in zip(*cols):
                x=y=0
                for q,((u,v),f) in enumerate(zip(entry,coeff[w[i]])):
                    if q%2:
                        u,v=-v,u
                    if q%4>=2:
                        f=-f
                    x+=u*f
                    y+=v*f
                row.append((x,y))
            B[w]=row
        A=B
    return A


def moments(ms,G):
    """Verify every fibre of both maps (p,q) to p+q and to p-q."""
    F=transform(ms,G)
    sums,diffs={},{}
    for p in G:
        for q in G:
            s=tuple(a+b for a,b in zip(p,q))
            h=sum(a*b for a,b in zip(G[p],G[q]))
            assert sums.setdefault(s,h)==h
            d=tuple(a-b for a,b in zip(p,q))
            x=y=0
            for (a,b),(u,v) in zip(F[p],F[q]):
                x+=a*u+b*v
                y+=b*u-a*v
            assert diffs.setdefault(d,(x,y))==(x,y)
    assert len(sums)==len(diffs)==prod(2*d+1 for d in ms)
    den,imag=diffs[(0,)*len(ms)]
    assert den>0 and not imag
    for d,(x,y) in diffs.items():
        assert diffs[tuple(-i for i in d)]==(x,-y)
    h=gcd(*(z for pair in diffs.values() for z in pair))
    return den//h,{d:(x//h,y//h) for d,(x,y) in diffs.items()}


def solve(ms,full=False,nodes=None):
    r,idx=first(ms)
    out={"degrees":ms,"first_failure":r if r else "infinity"}
    if not r:
        return out
    actual=tuple(ms[i] for i in idx)
    nodes=tuple(range(r)) if nodes is None else tuple(nodes)
    assert len(nodes)==r
    G,L,k=data(actual,nodes)
    short=[p for p in G if p[0]<actual[0]]
    sel=determinant_pivots([G[p] for p in short])
    # This proves both full rank and uniqueness of the diagonal shift.
    assert len(sel)==r
    for p in short:
        assert G[(p[0]+1,)+p[1:]]==tuple(x*u for x,u in zip(nodes,G[p]))
    all_ranks=[]
    for i,d in enumerate(actual):
        all_ranks.append(len(determinant_pivots([v for p,v in G.items() if p[i]<d])))
    # In this chart a shortening other than the first can lose rank at infinity.
    den,diffs=moments(actual,G)
    raw=json.dumps(sorted(diffs.items()),separators=(",",":")).encode()
    out.update(active_indices_zero_based=idx,nodes=nodes,
               kappa=str(k),tail_multiplier=L,
               independent_shortened_rows=[short[i] for i in sel],
               shortened_ranks=all_ranks,residual_violations=r,
               active_moments_sha256=sha256(raw).hexdigest(),
               denominator=den,spectator_phase=1)
    if full:
        # Extend by phase one on the other factors.
        out["difference_moments"]=[
            (w,diffs[tuple(w[i] for i in idx)])
            for w in product(*(range(-m,m+1) for m in ms))]
        assert len(out["difference_moments"])==prod(2*m+1 for m in ms)
    return out



def controls():
    """Determinants alone are insufficient. PSD cannot be dropped either."""
    failures=[]
    for a in range(1,9):
        r=2*a+2
        z=range(r)
        c=[(-1)**(r-1-i)*comb(r-1,i) for i in z]
        G={(p,u,v):tuple(x**p*(1 if u==v==0 else t if u==v==1 else 0)
                          for x,t in zip(z,c))
           for p,u,v in box((a,1,1))}
        moments((a,1,1),G)
        assert all(sum(x*y for x,y in zip(G[p,0,0],G[q,1,1]))==0
                   for p,q in product(range(a+1),repeat=2))
        rd=len(determinant_pivots([y for w,y in G.items() if w[0]<a]))
        assert rd==2*a and len(determinant_pivots(G.values()))==r
        failures.append([a,rd,r])
        # Change one residual coefficient without balancing it elsewhere.
        H,L,_=data((a,1,1),z)
        H[0,1,1]=(H[0,1,1][0]+L,)+H[0,1,1][1:]
        try:
            moments((a,1,1),H)
        except AssertionError:
            pass
        else:
            raise AssertionError("unbalanced interpolation survived")
    # Negative Toeplitz example supplied by the second referee.
    signs=[(a,a,b,b) for a,b in product((1,-1),repeat=2)]
    atoms=[tuple(prod(x**p for x,p in zip(s,t)) for t in box((1,)*4)) for s in signs]
    assert all(sum(x*y for x,y in zip(u,v))==16*(u==v) for u in atoms for v in atoms)
    assert all(len(set(col))==2 for col in zip(*signs))
    return {"representable_diagonal_controls_a_short_rank":failures,
            "unbalanced_rejected":len(failures),
            "without_PSD_negative_eigenvalues":[-16]*len(signs),
            "without_PSD_fixed_factors":0}


def suite():
    cases={}
    for dims in ([(a,b) for a in range(2,8) for b in range(2,8)]+
                 [(a,1,1) for a in range(1,13)]+
                 [(3,2,2),(4,2,1),(5,1,1,2),(1,1,5,1),(1,1),(3,1),(7,),()]):
        result=solve(dims)
        cases[str(dims)]=[result["first_failure"],result.get("active_indices_zero_based"),
                          result.get("shortened_ranks"),result.get("active_moments_sha256")]
    for dims in [(3,2),(2,3),(5,1,1),(1,1,1),(2,2)]:
        r,_=first(dims)
        z=tuple((-1)**i*(i+3) for i in range(r))
        cases["signed "+str(dims)]=solve(dims,False,z)["active_moments_sha256"]
    n=triple=pair=0
    for d in range(9):
        for ms in combinations_with_replacement(range(1,8),d):
            n+=1
            r,idx=first(ms)
            # Alternative enumeration using just the two smallest repeated
            # degrees and the three smallest degrees of the entire list.
            repeated=[u for u in ms if u>1]
            opts=[]
            if len(repeated)>1:
                opts.append(2*sum(repeated[:2])-2)
            if len(ms)>2:
                opts.append(2*sum(ms[:3])-2)
            assert r==min(opts,default=None)
            if idx:
                pair+=len(idx)==2
                triple+=len(idx)==3
    return {"regressions":cases,"shapes":n,"pair":pair,"triple":triple,
            "infinite":n-pair-triple,"negative_controls":controls()}


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("degrees",nargs="*",type=int)
    parser.add_argument("--moments",action="store_true")
    parser.add_argument("--nodes",type=int,nargs="+")
    opt=parser.parse_args()
    if any(x<1 for x in opt.degrees):
        parser.error("positive degrees required")
    if opt.nodes:
        r,_=first(tuple(opt.degrees))
        if len(opt.nodes)!=r or len(set(opt.nodes))!=r:
            parser.error("need distinct integer nodes, as many as the first rank of failure")
    print(json.dumps(solve(tuple(opt.degrees),opt.moments,opt.nodes)
                     if opt.degrees else suite(),sort_keys=True,indent=2))

