#!/usr/bin/env python3
"""Integer verification of fixed fibers, gluing data and spinor examples."""
import json
from itertools import combinations, product
from math import gcd
from collections import Counter

def require(ok):
    if not ok:
        raise ValueError("hypertree certificate failed")

def columns(*rows):
    require(len(rows)==4 and len(set(map(len,rows)))==1)
    return [tuple('-0+'.index(c)-1 for c in w) for w in zip(*rows)]

P=columns('00000000+++++++++','000+++++-0000++++',
          '0++-00++000++00++','+0+--0-0+0+0+-00+')
T=[(0,4,5),(0,9,10),(0,13,14),(1,5,7),(1,9,11),
   (1,14,15),(2,3,5),(2,9,12),(2,14,16),(3,11,13),
   (4,12,15),(6,8,11),(6,10,15),(7,10,16),(7,8,12)]
Q=columns('000000000+++++++++++++','0000+++++----00000++++',
          '0+++--00000++-00++--00','+-0+-0-0+-0-0--0-0-0-0')
W=[(6,7,8),(0,9,10),(0,14,15),(0,20,21),(1,10,11),
   (1,15,16),(2,5,7),(2,10,12),(2,15,17),(2,19,21),
   (3,4,7),(3,13,15),(3,18,21),(4,12,14),(4,17,20),
   (5,9,13),(11,14,18),(5,16,20),(6,12,16),(8,13,19)]
L=(0,7,6,8)
R=(5,14,11,18)

def wedge(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in combinations(range(len(a)),2))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def rank(rows):
    a=[list(row) for row in rows]
    r=0
    for j in range(len(a[0])):
        q=next((i for i in range(r,len(a)) if a[i][j]),None)
        if q is None:
            continue
        a[r],a[q]=a[q],a[r]
        for i in range(r+1,len(a)):
            if a[i][j]:
                b=[a[r][j]*x-a[i][j]*y for x,y in zip(a[i],a[r])]
                div=gcd(*b) or 1
                a[i]=[v//div for v in b]
        r+=1
    return r
def irreducible(n,F):
    require(len(F)==n-2 and set().union(*F)==set(range(n)))
    c=Counter(v for t in F for v in t)
    require(min(c.values())>=2 and all(len(set(t))==3 for t in F))
    mask=[sum(1<<x for x in t) for t in F]
    d=[n]*(len(F)+1)
    def recur(k,u,start):
        if k:
            d[k]=min(d[k],u.bit_count()-k)
        for j in range(start,len(mask)):
            recur(k+1,u|mask[j],j+1)
    recur(0,0,0)
    require(d[1]==d[-1]==2 and min(d[2:-1])>=3)
    return d[1:]
def triple(S,t):
    i,j,k=t
    for a,b in combinations(range(4),2):
        w=[0]*len(S)
        for x,y,z in ((i,j,k),(j,k,i),(k,i,j)):
            w[x]=S[y][a]*S[z][b]-S[y][b]*S[z][a]
        if any(w):
            require(all(w[h] for h in t))
            require(not any(dot(w,f) for f in zip(*S)))
            return w
    raise ValueError('zero wedge')
def edges(F):
    return set().union(*(set(combinations(t,2)) for t in F))
def seed(S,F,drop):
    n=len(S)
    require(rank(S)==4 and all(any(wedge(x,y)) for x,y in combinations(S,2)))
    mins=irreducible(n,F)
    E=edges(F)
    require(len(E)==3*len(F) and all(tuple(sorted(t))==t for t in F))
    require(all(dot((1,0,0,0,0,1),wedge(S[i],S[j]))==0 for i,j in E))
    cof=[triple(S,t) for t in F]
    cofrank=rank([r for j,r in enumerate(cof) if j not in drop])
    w=rank([wedge(S[i],S[j]) for i,j in edges([t for j,t in enumerate(F) if j not in drop])])
    require(cofrank==n-4 and w==5)
    # Rank n-2 at a different configuration proves the generic distinction on this graph.
    generic=rank([triple([(1,(i+2)**3,0,0) for i in range(n)],t) for t in F])
    require(generic==n-2)
    return dict(n=n,min_slack=mins,edge_count=len(E),relations=cofrank,span=w,generic=generic)
def witness():
    h=(3,-2,-4,-4,-2,-4)
    g=(4,-2,-4,-4,-2,-3)
    for a,b,c,d,e,f in (h,g):
        require(a*f-b*e+c*d==0)
    def val(q,i,j):
        return dot(q,wedge(P[i],P[j]))
    require(all(val(h,*e)==val(g,*e) for e in edges(T)))
    require(all(val(q,i,j) for q in (h,g) for i,j in combinations(range(17),2)))
    require(val(h,0,1)!=val(g,0,1))
    return [[val(q,i,j) for i,j in combinations(range(4),2)] for q in (h,g)]
def ab(v):
    x,y,z,w=v
    return ((w+x,y+z),(x,-z))
def ports():
    require(not set(L)&set(R))
    h=[(1,0),(0,1),(-1,1),(1,1)]
    for j,(c,d) in enumerate(zip(L,R)):
        require(ab(Q[c])==(h[j],(0,0)) and ab(Q[d])==((0,0),h[j][::-1]))
    require(tuple(sorted(L[1:]))==W[0] and tuple(sorted(R[1:]))==W[16])
    require(not any((min(i,j),max(i,j)) in edges(W) for c in (L,R) for i,j in zip([c[0]]*3,c[1:])))
    for v,u in combinations(Q,2):
        a,b=ab(v)
        c,d=ab(u)
        require(wedge(a,d)[0]+wedge(b,c)[0]==dot((1,0,0,0,0,1),wedge(v,u)))
    require({i for i,v in enumerate(Q) if ab(v)[1]==(0,0)}==set(L))
    require({i for i,v in enumerate(Q) if ab(v)[0]==(0,0)}==set(R))


# Gaussian integer pairs, with a common denominator per assembled chain.
def mul(x,y):
    a,b=x
    c,d=y
    return (a*c-b*d,a*d+b*c)
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])
def neg(x):
    return (-x[0],-x[1])
def scl(g,x):
    return (g*x[0],g*x[1])
def tm(M,p):
    return tuple(add(mul(x,p[0]),mul(y,p[1])) for x,y in M)
def mm(M,N):
    return tuple(zip(*(tm(M,c) for c in zip(*N))))
def ket(g,v):
    return tuple(scl(g,x) for x in v)
def minor(x,y):
    return add(mul(x[0],y[1]),neg(mul(x[1],y[0])))
def chain(parameters,signs,A=((1,5),(3,2))):
    require(len(signs)==len(parameters))
    U=(((1,0),(0,0)),((0,0),(1,0)))
    pos=[]
    entry=[]
    triangles=[]
    den=1
    for j,((x,y,t,d),sign) in enumerate(zip(parameters,signs)):
        require(x*x+y*y+t*t==d*d and t and d>0 and sign in (-1,1))
        Z=(((x,t*sign),(y,0)),((y,0),(-x,t*sign)))
        def real(w):
            return tuple((dot(row,w),0) for row in A)
        def evaluate(v):
            a,b=ab(v)
            return tm(U,tuple(map(add,ket(d,real(a)),tm(Z,real(b)))))
        local=[evaluate(v) for v in Q]
        idx=dict(zip(L,entry))
        pos=[ket(d,u) for u in pos]
        for w,u in enumerate(local):
            if w in idx:
                require(pos[idx[w]]==u)
            else:
                idx[w]=len(pos)
                pos.append(u)
        triangles.extend(tuple(sorted(idx[h] for h in tri)) for h,tri in enumerate(W)
                         if not ((j and h==0) or (j+1<len(signs) and h==16)))
        entry=[idx[h] for h in R]
        U=mm(U,Z)
        A=tuple(row[::-1] for row in A)
        den*=d
    require(len(pos)==18*len(signs)+4 and len(triangles)==len(pos)-2)
    require(len(edges(triangles))==3*len(triangles))
    values={pair:minor(pos[pair[0]],pos[pair[1]]) for pair in combinations(range(len(pos)),2)}
    require(all(p!=(0,0) for p in values.values()))
    e={pair:values[pair] for pair in edges(triangles)}
    require(all(not w[1] for w in e.values()))
    norms=[sum(dot(a,a) for a in v) for v in pos]
    return (den,norms,e),tuple(values.values()),triangles,pos

def steps(params):
    choices=list(product((-1,1),repeat=len(params)))
    data=[chain(params,s) for s in choices]
    require(all(r[0]==data[0][0] for r in data))
    require(len(set(r[1] for r in data))==len(data))
    return dict(labels=len(data[0][0][1]),denominator=data[0][0][0],
                distinct=len(choices),recorded=len(data[0][0][2]))


def chirality(v):
    from fractions import Fraction
    a,b,c=[v[i] for i in (0,9,10)]
    def h(p,q):
        return add(*(mul((z[0],-z[1]),w) for z,w in zip(p,q)))
    v=mul(h(a,b),mul(h(b,c),h(c,a)))[1]
    return Fraction(v,h(a,a)[0]*h(b,b)[0]*h(c,c)[0])
def run():
    ports()
    p=[(2,3,6,7),(4,4,7,9),(2,-6,9,11),(3,4,12,13)]
    a=[]
    for A in [((1,5),(3,2)),((5,1),(2,3))]:
        s=[chirality(chain(p[:1],[j],A)[3]) for j in (1,-1)]
        require(s[0]==-s[1] and 20*s[0]>1)
        a.append(str(s[0]))
    require(a==['726/4655','6936/131075'])
    return dict(first=seed(P,T,()),second=seed(Q,W,(0,16)),
                coordinates=witness(),chirality=a,settings=p,
                chain=[steps(p[:i]) for i in range(1,5)])
if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))

