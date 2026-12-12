#!/usr/bin/env python3
"""Certified reference budget and exact finite design check for paper/main.tex.
Example: python3 proofs/recovery.py 4 2 50000 --gap 1/20
The GHZ lower bound concerns lists with only nontrivial restricted partitions.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import argparse
import json


def design(d):
    """Accumulate the second moment as pairs of uniform exponents."""
    words = [(0,)+x for x in product(range(4),repeat=d-1)]
    for i,j,k,l in product(range(d),repeat=4):
        histogram=Counter((w[i]-w[j]+w[k]-w[l])%4 for w in words)
        assert histogram[1]==histogram[3]
        first=Q(histogram[0]-histogram[2],len(words))
        second=int(i==j==k==l)
        assert first+second==int(i==j and k==l)+int(i==l and j==k)
    return {"phase_representatives":len(words),"entries":d**4}


def bounds(n,d,M,gap):
    if d<2 or n<2 or M<0 or not 0<gap<=1:
        raise ValueError("require n,d>=2, M>=0 and 0 < gap <= 1")
    h=3*d-2
    v=d*d+d-2
    m=M//h
    c=4*n*n*h*v
    upper=min(1,Q(c,m)) if m else 1
    # e^x >= 1+x gives this rational lower estimate from the exponential.
    lower=Q(1,2) if M<n else Q(n*n,2*(2*M+n*n))
    assert Q(n*n,4*(M+n*n)) <= lower <= upper
    budget=h*(c//gap+1)
    assert Q(c,budget//h)<gap<=Q(c,budget//h-1)
    return dict(n=n,d=d,M=M,repetitions=m,extra=M-m*h,
                directions=h,upper=upper,GHZ_lower=lower,gap=gap,
                M_sufficient_for_strict_gap=budget,usable=upper<gap)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n_d_M",type=int,nargs="*")
    p.add_argument("--gap",type=Q,default=Q(1,20))
    args=p.parse_args()
    if len(args.n_d_M)==3:
        obj=bounds(*args.n_d_M,args.gap)
    elif not args.n_d_M:
        cases=[]
        for n in (2,3,4,7,16):
            for d in (2,3,5,10):
                m=bounds(n,d,0,args.gap)["M_sufficient_for_strict_gap"]
                for M in (0,n-1,n,m-1,m):
                    b=bounds(n,d,M,args.gap)
                    assert b["usable"]==(M>=m)
                    cases.append(b)
        obj={"design":{d:design(d) for d in range(2,6)},"examples":cases}
    else:
        p.error("supply n d M together")
    print(json.dumps(obj,default=str,sort_keys=True,indent=2))


if __name__=="__main__":
    main()
