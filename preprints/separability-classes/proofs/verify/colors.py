#!/usr/bin/env python3
"""Exact ideal membership for the color-symmetric GHZ section. Standard library.

Specify one input JSON with q, n, maximal (block labels by site), diagonal
(per word, one value for each equality partition), and coherence. The optional
default diagonal is zero. Entries must be integers or rational strings.
All state data may be unnormalized. Output gives a primal mixture for a yes,
or a dual observable for a no. The two agree at the boundary. With no options
run the examples. --noise produces a white-noise threshold for a chosen ideal.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb, prod
from pathlib import Path

def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)

def rat(a):
    if type(a) not in (int, str, Q):
        raise ValueError("use an integer or a fraction string")
    return Q(a)

def positive_integer(a, least=2):
    if type(a) is not int or a<least:
        raise ValueError("invalid site count or dimension")
    return a

def canon(seq):
    names={}
    return tuple(names.setdefault(x,len(names)+1) for x in seq)

def parse(seq,n):
    if isinstance(seq,str):
        seq=seq.split('.') if '.' in seq else list(seq)
    if len(seq)!=n or not all(type(y) in (str,int) for y in seq):
        raise ValueError("expected one block label per site")
    return canon(seq)

def name(p):
    return ('.' if max(p)>9 else '').join(map(str,p))

def refines(p,q):
    links={}
    return all(links.setdefault(i,j)==j for i,j in zip(p,q,strict=True))

def maxima(n,seq):
    if not seq:
        raise ValueError("empty ideal")
    s={parse(z,n) for z in seq}
    return tuple(sorted(p for p in s if not any(p!=q and refines(p,q) for q in s)))

def generated(p,M):
    return any(refines(p,s) for s in M)

@lru_cache(None)
def partitions(n):
    if n==1:
        return ((1,),)
    return tuple(p+(x,) for p in partitions(n-1) for x in range(1,2+max(p)))

def falling(n,k):
    return prod(range(n-k+1,n+1)) if k<=n else 0

def load_json(path):
    def unique(pairs):
        a=dict(pairs)
        if len(pairs)!=len(a):
            raise ValueError("duplicate key")
        return a
    def reject(x):
        raise ValueError("use fractions, not decimal literals")
    return json.loads(Path(path).read_text(),object_pairs_hook=unique,
                      parse_float=reject,parse_constant=reject)

def validated_input(raw):
    q=positive_integer(raw["q"])
    n=positive_integer(raw["n"])
    M=maxima(n,raw["maximal"])
    d={p:rat(raw.get("default",0)) for p in partitions(n) if max(p)<=q}
    seen=set()
    for key,a in raw["diagonal"].items():
        p=parse(key,n)
        if p not in d or p in seen:
            raise ValueError("duplicate or absent equality type")
        d[p]=rat(a)
        seen.add(p)
    if any(z<0 for z in d.values()):
        raise ValueError("negative population")
    t=rat(raw["coherence"])
    a=d[(1,)*n]
    if min(a-t,a+(q-1)*t)<0:
        raise ValueError("constant sector is not positive")
    if not any(d.values()):
        raise ValueError("zero operator")
    return n,q,M,d,t

def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),Q())

def pack(A,b):
    """Maximize 1^T x subject to Ax<=b and x>=0. Bland's rule, exact certificate."""
    m=len(A)
    k=len(A[0])
    if not all(len(row)==k for row in A) or len(b)!=m or min(b)<0:
        raise ValueError("bad packing instance")
    tableau=[[rat(v) for v in row]+[Q(i==j) for j in range(m)]+[rat(b[i])]
             for i,row in enumerate(A)]
    tableau.append([-Q(1)]*k+[Q()]*(m+1))
    basis=list(range(k,k+m))
    pivots=0
    while True:
        enter=next((j for j,a in enumerate(tableau[-1][:-1]) if a<0),None)
        if enter is None:
            break
        opts=[(tableau[i][-1]/row[enter],basis[i],i) for i,row in enumerate(tableau[:-1])
              if row[enter]>0]
        if not opts:
            raise ValueError("unbounded packing problem")
        leave=min(opts)[2]
        scale=tableau[leave][enter]
        t=[v/scale for v in tableau[leave]]
        for i,row in enumerate(tableau):
            if row[enter] and i!=leave:
                factor=row[enter]
                tableau[i]=[v-factor*w for v,w in zip(row,t,strict=True)]
        tableau[leave]=t
        basis[leave]=enter
        pivots+=1
    x=[Q()]*(k+m)
    for i,j in enumerate(basis):
        x[j]=tableau[i][-1]
    x=x[:k]
    y=tableau[-1][k:-1]
    check(min(x+y)>=0,"negative solution")
    check(all(dot(row,x)<=c for row,c in zip(A,b,strict=True)),"primal infeasible")
    check(all(dot(col,y)>=1 for col in zip(*A,strict=True)),"dual infeasible")
    check(sum(x)==dot(b,y)==tableau[-1][-1],"duality gap")
    return x,y,pivots

def cost(q,r,k):
    if k==1:
        return Q(q-1,r-1)
    return Q(comb(r-2,k-2),comb(q-2,k-2))

def colors_problem(n,q,M,d,positive):
    columns=[(p,r) for p in M for r in (range(2,q+1) if positive else [2])]
    rows=sorted(d)
    A=[[cost(q,r,max(s)) if refines(p,s) else Q() for p,r in columns] for s in rows]
    return columns,rows,A,[d[s] for s in rows]

def cert(raw):
    n,q,M,d,t=validated_input(raw)
    columns,rows,A,b=colors_problem(n,q,M,d,t>=0)
    x,y,steps=pack(A,b)
    limit=sum(x)
    factor=Q(1) if abs(t)>limit else abs(t)/limit if limit else Q()
    mass=[v*factor for v in x]
    remainder=[s-dot(row,mass) for s,row in zip(b,A,strict=True)]
    tr=sum(d[p]*falling(q,max(p)) for p in d)
    check(min(remainder)>=0,"negative remainder")
    check(sum(mass)==min(limit,abs(t)),"wrong reconstruction")
    check(sum(remainder[i]*falling(q,max(p)) for i,p in enumerate(rows))
          +sum(v*Q(q*(q-1)*r**max(p),r*(r-1)) for v,(p,r) in zip(mass,columns,strict=True))==tr,
          "trace mismatch")
    return {"q":q,"n":n,"trace":str(tr),"maximal":[name(p) for p in M],
            "sign":"negative" if t<0 else "positive","coherence":str(t),
            "separable":abs(t)<=limit,"maximum_absolute_coherence":str(limit),
            "primal_at":"input" if abs(t)<=limit else "boundary",
            "atoms":[[name(p),r,str(v)] for (p,r),v in zip(columns,mass,strict=True) if v],
            "diagonal_remainder":{name(s):str(v) for s,v in zip(rows,remainder,strict=True) if v},
            "dual_per_equality_mean":{name(s):str(v) for s,v in zip(rows,y,strict=True) if v},
            "dual_reading":str(dot(b,y)-abs(t)),"pivots":steps}

def noisy(n,q,ideal):
    n=positive_integer(n)
    q=positive_integer(q)
    M=maxima(n,ideal)
    if (1,)*n in M:
        return {"n":n,"q":q,"critical_GHZ_fraction":"1","whole_space":True}
    cuts=[s for s in partitions(n) if max(s)==2]
    A=[[Q(refines(p,s)) for p in M] for s in cuts]
    x,y,steps=pack(A,[Q(1)]*len(cuts))
    Y=sum(x)
    for s in partitions(n):
        if max(s)>1:
            check(sum(v for p,v in zip(M,x,strict=True) if refines(p,s))<=1,"higher coverage")
    p=Y/(Y+q**(n-1))
    return {"n":n,"q":q,"maximal":[name(z) for z in M],
            "critical_GHZ_fraction":str(p),"critical_white_fraction":str(1-p),
            "packing":str(Y),"pivots":steps,
            "primal":{name(z):str(v) for z,v in zip(M,x,strict=True) if v},
            "dual":{name(z):str(v) for z,v in zip(cuts,y,strict=True) if v}}

def self_test():
    inputs=[load_json(Path(__file__).resolve().parents[1]/"examples"/"colors.json")]
    for q in range(2,8):
        for r in range(2,q+1):
            for k in range(1,q+1):
                check(cost(q,r,k)==Q(falling(r,k)*q*(q-1),falling(q,k)*r*(r-1)),
                      "incidence coefficient")
        for k in range(3,q+1):
            slopes=[(cost(q,r+1,k)-cost(q,r,k))/(cost(q,r+1,1)-cost(q,r,1))
                    for r in range(2,q)]
            check(slopes==sorted(slopes,reverse=True) and all(s<=0 for s in slopes),
                  "color interpolation")
    neg={"n":3,"q":3,"maximal":["123"],"diagonal":{"111":2},"default":1,"coherence":-1}
    # A qutrit example in which PPT on all cuts misses nonseparability.
    base={"q":3,"n":3,"default":1,"diagonal":{"123":0},"coherence":1}
    inputs.extend([neg,{**base,"maximal":["123"]},{**base,"maximal":["122"]},
                   {**base,"maximal":["123"],"coherence":"1/2"},
                   {**base,"maximal":["123"],"coherence":"3/4","diagonal":{"123":"1/2"}}])
    solutions=list(map(cert,inputs))
    check([s["separable"] for s in solutions[1:]]==[True,False,True,True,True],"outcomes")
    check(solutions[-1]["maximum_absolute_coherence"]=="3/4","interpolation breakpoint")
    ghz=[]
    for n in range(2,6):
        for q in (2,3,5):
            for k in range(1,n):
                M=[p for p in partitions(n) if max(p)==k+1]
                data=noisy(n,q,M)
                Y=Q(data["packing"])
                if k==1:
                    check(Y==2**(n-1)-1,"all cuts")
                if k==n-1:
                    check(Y==1,"singleton partition")
                ghz.append(data)
    return {"color_section":solutions,"white_noise":ghz}

def main():
    p=ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group()
    group.add_argument("--input",type=Path)
    group.add_argument("--noise",nargs=3,metavar=("N","Q","MAXIMAL"),
                       help="e.g. 4 3 1122,1212,1221")
    args=p.parse_args()
    if args.input:
        result=cert(load_json(args.input))
    elif args.noise:
        n,q,words=args.noise
        result=noisy(int(n),int(q),words.split(','))
    else:
        result=self_test()
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=="__main__":
    main()

