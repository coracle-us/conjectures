"""Universal interval checks, with integer affine forms in q,m,t,1."""
from itertools import product
from functools import lru_cache
from math import gcd
from functools import reduce

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(n,a): return tuple(n*x for x in a)
def sub(a,b): return add(a,mul(-1,b))
def const(n): return (0,0,0,n)
Q=(1,0,0,0)
M=(0,1,0,0)
T=(0,0,1,0)
Z=const(0)

@lru_cache(None)
def possible(rows):
    # Each row means sum(coef[i]*var[i])+constant >= 0 over integers.
    # At each step divide by the gcd of variable coefficients, rounding the
    # constant downward. Combine opposite-signed lower and upper bounds.
    if not rows: return True
    simplified={}
    for row in rows:
        k=reduce(gcd,row[:-1],0)
        if k==0:
            if row[-1]<0: return False
            continue
        a=tuple(x//k for x in row[:-1])
        simplified[a]=min(simplified.get(a,row[-1]//k),row[-1]//k)
    rr=[a+(v,) for a,v in simplified.items()]
    pos=[a for a in rr if a[0]>0]
    neg=[a for a in rr if a[0]<0]
    new={a[1:] for a in rr if a[0]==0}
    for a,b in product(pos,neg):
        new.add(add(mul(-b[0],a[1:]),mul(a[0],b[1:])))
    return possible(tuple(sorted(new)))

def within(x,l,h): # half-open [l,h)
    return (sub(x,l),sub(sub(h,x),const(1)))

def mex(ns):
    return next(i for i in range(len(ns)+1) if i not in ns)

def verify(second):
    A=mul(4,M)
    B=add(A,mul(4,T)) if second else mul(8,M)
    P=add(B,A) if second else add(B,const(3))
    blocks=[(Z,A,"0011"),(A,B,"0213"),
            (B,P,"2233" if second else "021")]
    moves=[const(2),add(A,const(1)),add(A,const(2))]
    if second: moves.append(sub(B,const(1)))
    base=(sub(M,const(1)),)
    if second: base+=(sub(T,const(1)),sub(M,T))
    # All nonconstant coefficients of any heap location and word boundary
    # are multiples of 4, so the subscript within the block is constant mod 4.
    def options(y,past=False):
        if past:
            yield None,(sub(const(-1),y),)
        for shift in ([0] if past else [-1,0,1]):
            v=add(y,mul(shift,P))
            for l,h,pattern in blocks:
                r=sub(v,l)
                assert all(n%4==0 for n in r[:-1])
                digit=r[-1]%4
                if digit<len(pattern):
                    yield int(pattern[digit]),within(v,l,h)
    def class_rev(x,g):
        if not second: return [(g,())]
        # H: 4m-1 <= x < 4(m+t)-1 and x=3 mod4
        # K: 4m+1 <= x < 4(m+t)+1 and x=1 mod4
        a=x[-1]%4
        if a not in (1,3): return [(g,())]
        offset=const(1 if a==1 else -1)
        l,h=add(A,offset),add(B,offset)
        return [(1 if a==1 else 0,within(x,l,h)),
                (g,(sub(sub(l,x),const(1)),)),(g,(sub(x,h),))]
    for a in range(4):
        x=add(mul(4,Q),const(a))
        for g,conds in options(x,True):
            if g is None: continue
            for direction,past in [(-1,True),(-1,False),(1,False)]:
                def visit(i,values,rows):
                    if not possible(rows): return
                    if i==len(moves):
                        vals=[v for v in values if v is not None]
                        if direction<0:
                            assert mex(vals)==g
                        else:
                            for rr,c in class_rev(x,g):
                                if possible(rows+c): assert mex(vals)==rr
                            if second and a in (1,3):
                                l=add(A,const(1 if a==1 else -1))
                                h=add(B,const(1 if a==1 else -1))
                                if possible(rows+within(x,l,h)):
                                    assert (g==2 if a==1 else g!=0)
                        if second and len(vals)==4: assert any(vals)
                        return
                    for val,c in options(add(x,mul(direction,moves[i])),past):
                        visit(i+1,values+[val],rows+c)
                visit(0,[],base+conds)
    print("II" if second else "I","universal word checks passed")

if __name__=="__main__":
    verify(False)
    verify(True)
