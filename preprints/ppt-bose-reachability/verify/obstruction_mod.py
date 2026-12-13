"""Check the closedness obstructions directly on integer matrix rows, modulo 101."""
from itertools import product, combinations_with_replacement as pairs
from math import prod

def grid(d):
    return list(product(*map(range,d)))

def kernel(d,cut):
    if d in ((2,4),(4,2)):
        original = [{0:1,5:-1},{1:1,6:-1},{2:2,4:1,7:-2}]
        def one(n):
            a,b = divmod(n,4)
            if sum(cut)%2: b=3-b
            return (a,b) if d==(2,4) else (b,a)
        return [{one(n):c for n,c in eq.items()} for eq in original]
    if d == (2,2,2):
        z,o,p,m = (1,0),(0,1),(1,1),(1,-1)
        vectors = [(z,o,p),(o,p,z),(p,z,o),(m,m,m)]
    else:
        assert d == (3,3)
        z,o,t=(1,0,0),(0,1,0),(0,0,1)
        u,v,s=(1,-1,0),(0,1,-1),(1,1,1)
        vectors = [(z,u),(u,t),(t,v),(v,z),(s,s)]
    return [{x:prod(a[b] for a,b in zip(vec,x)) for x in grid(d)}
            for vec in vectors]

def check(d):
    slots = grid((d[0],)+d)
    def bose(x):
        return tuple(sorted(x[:2]))+x[2:]
    ids = sorted(set(map(bose,slots)))
    ix = {k:i for i,k in enumerate(pairs(ids,2))}
    def swap(x,y,mask):
        return bose(tuple(b if c else a for a,b,c in zip(x,y,mask)))
    piv = {}
    for cut in grid((2,)*len(d)):
        mask=(cut[0],0)+cut[1:]
        for eq,s,y in product(kernel(d,cut),range(d[0]),slots):
            row=[0]*len(ix)
            for x,c in eq.items():
                if not c: continue
                t=(x[0],s)+x[1:]
                pair=tuple(sorted((swap(t,y,mask),swap(y,t,mask))))
                row[ix[pair]]+=c
            for j in range(len(row)):
                a=row[j]%101
                if not a: continue
                if j in piv:
                    row=[(u-a*v)%101 for u,v in zip(row,piv[j])]
                else:
                    piv[j]=[u*pow(a,-1,101)%101 for u in row]
                    break
    print(d, 'rank', len(piv), 'of',len(ix))
    assert len(piv)==len(ix)

if __name__=='__main__':
    for d in [(2,2,2),(2,4),(4,2),(3,3)]:
        check(d)
