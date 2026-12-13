#!/usr/bin/env python3
"""Exact three-qubit test in the Pauli frames of klein/main.tex.

--state A B C U V returns both determinants and an exact orbit recipe.
--retention r1 r2 r3 optimizes over all three-qubit UPBs.
Add --sines x1 x2 x3 for a particular UPB (xj = sin(theta_j)^2).
Enter integers or rational strings. Uses no real-number approximations.
"""
from fractions import Fraction as F
from itertools import product
from math import prod, isqrt
from collections import Counter
from argparse import ArgumentParser
import json

if not __debug__:
    raise ValueError("assertions required")


def strlist(xs):
    return list(map(str,xs))


def test(x):
    A,B,C,U,V=x
    length=sum(t*t for t in x)
    defect=U*V-A*B*C
    f=1-length-2*defect
    g=1-length+2*defect
    for sign,det in [(1,f),(-1,g)]:
        assert det==(1-A*A)*(1-C*C)-(B-sign*A*C)**2-(U+sign*V)**2
    kind=("outside state space" if length>1 else "PPT entangled" if min(f,g)<0
          else "fully separable")
    out=dict(components=strlist(x),determinants=strlist([f,g]),verdict=kind)
    if length<=1:
        out["rank"]=4 if length==1 else 8
    if min(f,g)>=0:
        out["length"]=out["rank"]
        if f==g==0:
            out["orbits"]=1
        else:
            out["orbits"]=2
            out["chord"]=chord(x,f,g)
    return out


def chord(x,f,g):
    # Hold A and C fixed. Store all coefficients in Q[w] modulo w^2-D.
    A,t,C,U,V=x
    a=A*C
    s=(1-A*A)*(1-C*C)
    u,v=U+V,U-V
    swap=f<g
    if swap:
        f,g,u,v,a=g,f,v,u,-a
    assert f>0 and g>=0
    D=F(0)
    def ring(b):
        return (F(b),F(0))
    if g==0:
        dt,du,dv=ring(0),ring(1),ring(0)
        case="edge"
    elif f==g:
        dt,du,dv=(ring((u-v)/(2*a)),ring(1),ring(1)) if a else (ring(1),ring(0),ring(0))
        case="equal"
    else:
        R=f/g
        q=R-1
        H=q*t+(R+1)*a
        L=H*H/q+R*v*v
        assert L-u*u==q*s+4*R*a*a/q>0
        D=(L-u*u)/(q*R)
        dt=(u*H/(q*L),R*v/L)
        du=ring(1)
        dv=(u*v/L,-H/L)
        case="hyperboloid"
    def lin(b,c,d=1,e=1):
        return tuple(d*h+e*j for h,j in zip(b,c))
    def scale(b,r):
        return (b[0]*r,b[1]*r)
    def sq(b):
        b0,b1=b
        return (b0*b0+D*b1*b1,2*b0*b1)
    # The two polynomials F_sigma of the affine parameter have common roots.
    # Return [alpha,beta,gamma] for -F_plus.
    alpha=lin(sq(dt),sq(du))
    beta=lin(dt,du,2*(t-a),2*u)
    gamma=ring(-f)
    assert scale(alpha,g)==scale(lin(sq(dt),sq(dv)),f)
    assert scale(beta,g)==scale(lin(dt,dv,2*(t+a),2*v),f)
    # The leading coefficient is positive and the constant negative.
    assert alpha[0]>0 and alpha[0]**2>D*alpha[1]**2 and gamma[0]<0
    # Undo a possible ordering change.
    dU=lin(du,dv,F(1,2),F(1,2))
    dV=lin(du,dv,F(1,2),F(-1,2))
    if swap:
        dV=scale(dV,-1)
    return {"case":case,"square_root":str(D),
            "direction":[strlist(b) for b in (ring(0),dt,ring(0),dU,dV)],
            "quadratic_descending":[strlist(b) for b in (alpha,beta,gamma)]}


def cmp(x):
    return int(x>0)-int(x<0)


def radical(c,d):
    # c + sqrt(d) with d nonnegative.
    assert d>=0
    x,y=isqrt(d.numerator),isqrt(d.denominator)
    if x*x==d.numerator and y*y==d.denominator:
        return str(c+F(x,y))
    return {"rational":str(c),"plus_sqrt":str(d)}


def inside(c,d):
    return c<=1 and (1-c)**2>=d


def noise(rs,ss=None):
    assert all(0<=x<=1 for x in rs)
    x,y,z=[w*w for w in rs]
    D=x*y*z
    ab,ac,bc=x*y,x*z,y*z
    p,q,h=3*D-ab,3*D-ac,3*D-bc
    costs=(p,q,h)
    worst=max(ab,ac,bc)
    corner="vertex"
    if min(costs)>0:
        sides=[1/t for t in costs]
        if 2*max(sides)<sum(sides):
            corner="triangle"
            worst=3*D-sum(costs)/2+(p*q/h+p*h/q+q*h/p)/4
            assert worst>max(ab,ac,bc)
        elif 2*max(sides)==sum(sides):
            corner="degenerate"
    out=dict(retentions=strlist(rs),costs=strlist(costs),case=corner,
             supremum=str(worst),all_UPBs_separable=worst<=1)
    if ss is not None:
        assert all(0<=x<=1 for x in ss)
        A,B,C=ss
        a,b,c=A*B,(1-A)*C,(1-B)*(1-C)
        e,f=(1-A)*B*(1-C),A*(1-B)*C
        assert a+b+c+e+f==1 and e*f==a*b*c
        base=ab*a+ac*b+bc*c+D*(e+f)
        square=16*D*D*e*f
        assert base<=worst and square<=(worst-base)**2
        out.update(squared_sines=strlist(ss),score=radical(base,square),
                   separable=inside(base,square))
    return out


def suite():
    count=Counter()
    for nums in product(range(-3,4),repeat=5):
        x=tuple(F(i,3) for i in nums)
        result=test(x)
        count[result["verdict"]]+=1
        if "chord" in result:
            count[result["chord"]["case"]]+=1
    obs=[test(tuple(map(F,point))) for point in [
         [0,0,0,"3/5","3/5"],[0,0,0,"3/5","-3/5"],
         ["1/2","1/2","1/2","1/3","1/3"],
         ["1/8","1/4","-1/5","1/6","1/9"],
         [0,0,0,0,0],[0,1,0,0,0]]]
    assert obs[0]["verdict"]==obs[1]["verdict"]=="PPT entangled"
    assert obs[2]["verdict"]=="fully separable"
    ret=F(3,4),F(1),F(1)
    shifted=noise(ret,(F(1,2),)*3)
    best=noise(ret,(F(1,2),F(2,11),F(2,11)))
    assert shifted["score"]=="61/64" and best["score"]==best["supremum"]=="45/44"
    grid=[F(t,6) for t in range(7)]
    angles=list(product((F(0),F(1,3),F(1,2),F(1)),repeat=3))
    families=Counter()
    for rates in product(grid,repeat=3):
        families[noise(rates)["case"]]+=1
        for angles2 in angles:
            noise(rates,angles2)
    # Outward rounding by exact dyadic bisection in x = r^2.
    lo,hi=F(0),F(1)
    for _ in range(80):
        z=(lo+hi)/2
        if 3*z*z*(1+z)>4:
            hi=z
        else:
            lo=z
    assert 3*lo*lo*(1+lo)<4<3*hi*hi*(1+hi)
    return dict(state_lattice=count,examples=obs,profile_counts=families,
                instance_count=len(angles)*len(grid)**3,shifts=shifted,
                asymmetric=best,shifts_root_squared=strlist((lo,hi)))


if __name__=="__main__":
    ps=ArgumentParser(description=__doc__)
    modes=ps.add_mutually_exclusive_group()
    modes.add_argument("--state",nargs=5,type=F)
    modes.add_argument("--retention",nargs=3,type=F)
    ps.add_argument("--sines",nargs=3,type=F)
    args=ps.parse_args()
    if args.sines and not args.retention:
        ps.error("--sines requires --retention")
    if any(w<0 or w>1 for w in (args.retention or [])+(args.sines or [])):
        ps.error("retentions and squared sines must lie between zero and one")
    result=test(args.state) if args.state else noise(args.retention,args.sines) if args.retention else suite()
    print(json.dumps(result,sort_keys=True,indent=2))

