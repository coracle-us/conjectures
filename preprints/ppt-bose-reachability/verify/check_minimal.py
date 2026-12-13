"""Rational linear obstructions to two-copy support-preserving PPT extensions."""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from check_tiles import nullspace, tiles
def basis(dims):
    return list(product(*(range(d) for d in dims)))
def tensor(args):
    vals=[1]
    for v in args:
        vals=[a*b for a,b in product(vals,v)]
    return vals
def upb(products):
    prodvec=[tensor(v) for v in products]
    n=len(prodvec[0])
    for i,v in enumerate(prodvec):
        for u in prodvec[i+1:]:
            assert sum(x*y for x,y in zip(u,v))==0
    return [[int(i==j)-sum(Q(v[i]*v[j],sum(x*x for x in v)) for v in prodvec)
             for j in range(n)] for i in range(n)]
def shifts():
    o=(1,0)
    l=(0,1)
    p=(1,1)
    m=(1,-1)
    return (2,2,2),upb([(o,l,p),(l,p,o),(p,o,l),(m,m,m)])
def horodecki(reverse=False):
    d=(2,4)
    sigma=[[0]*8 for _ in range(8)]
    for i in range(3):
        for l,j in product((i,i+5),repeat=2):
            sigma[l][j]+=3
    sigma[3][3]=3
    for l,j in product((4,7),repeat=2):
        sigma[l][j]+=(2 if l==4 else 1)*(2 if j==4 else 1)
    assert sum(sigma[i][i] for i in range(8))==26
    assert all(sigma[4*i+q][4*j+p]==sigma[4*i+3-p][4*j+3-q]
               for i,j in product(range(2),repeat=2) for p,q in product(range(4),repeat=2))
    if not reverse:return d,sigma
    perm=[4*i+j for j,i in basis((4,2))]
    return (4,2),[[sigma[i][j] for j in perm] for i in perm]
def row_index(i,j,cut):
    return tuple(y if t else x for x,y,t in zip(i,j,cut))
def kernel_vectors(dims,rho):
    states=basis(dims)
    stateid={s:i for i,s in enumerate(states)}
    for cut in basis((2,)*len(dims)):
        mt=[[rho[stateid[row_index(i,j,cut)]][stateid[row_index(j,i,cut)]] for j in states] for i in states]
        for v in nullspace(mt,len(mt)):
            for a in range(dims[0]):
                yield cut,[(x,(s[0],a)+s[1:]) for s,x in zip(states,v) if x]
def prolong(dims,kv):
    states=basis((dims[0],)+dims)
    swap=[(s[1],s[0])+s[2:] for s in states]
    def equations():
        for s,t in zip(states,swap):
            if s<t:yield [int(k==s)-int(k==t) for k in states]
        for cut,v in kv:
            if not any(cut):
                vec={s:x for x,s in v}
                yield [vec.get(k,0) for k in states]
    cols=nullspace(equations(),len(states))
    return {s:[v[j] for v in cols] for j,s in enumerate(states)}
def verify(dims,rho,verbose=True):
    kv=list(kernel_vectors(dims,rho))
    U=prolong(dims,kv)
    r=len(next(iter(U.values())))
    ci=list(combinations_with_replacement(range(r),2))
    def equations():
        for cut,v in kv:
            # The extra repeated slot is the second one.
            # A global transpose swaps the cut, so fixing slot 2 is sufficient.
            mask=(cut[0],0)+cut[1:]
            if not any(mask):continue
            for j in U:
                vals=[(x,U[row_index(i,j,mask)],U[row_index(j,i,mask)]) for x,i in v]
                yield [sum(x*(a[l]*b[h]+(l!=h)*a[h]*b[l]) for x,a,b in vals) for l,h in ci]
    sol=nullspace(equations(),len(ci))
    if verbose:print('dims',dims,'prolongation',r,'remaining free parameters',len(sol))
    return U,ci,sol
if __name__=='__main__':
    cases = [shifts(),horodecki(),horodecki(True),((3,3),upb(tiles))]
    for data,expected in zip(cases,[4,6,8,3]):
        U,ci,sol=verify(*data)
        assert len(next(iter(U.values())))==expected and not sol
