"""Parametric verification for III and V. Run with python3 families.py."""
from symbolic import *
C=const
f=lambda a:mul(4,a)
b=add(f(M),C(1))
c=add(b,C(1))
L=add(b,c)
unit=[C(2),b,c]

def verify_family(r,high,k,stable=False):
    # t=floor(u/4). 'high' separates t>=m from t<m.
    u=add(f(T),C(r))
    base=(sub(M,C(1)),T,sub(sub(L,C(1)),u))
    if stable:
        if r==1: base+=(sub(T,mul(2,M)),sub(mul(2,M),T))
    else:
        base+=((sub(T,M) if high else sub(sub(M,T),C(1))),)
        if r==1:base+=(sub(sub(mul(2,M),T),C(1)),)
    n=mul(k,L)
    d=add(add(add(n,c),C(1)),u)
    z=c if r==1 else b
    P=L if stable else add(d,z)
    blocks=[]
    for j in range(1 if stable else k+2):
        l=mul(j,L)
        h=add(l,f(M))
        e=add(h,f(M))
        for low,up,word in [(l,h,'0011'),(h,e,'0213'),(e,add(l,L),'021')]:
            blocks.append((low,up,word,True))
    if not stable:
        middle=None
        if r==0: tail='3223'
        if r==1:
            if high:tail='2130'
            else:
                middle=add(d,sub(f(sub(M,T)),C(1)))
                blocks.append((d,middle,'2233',False))
                tail='0213'
        if r==3:
            if not high: tail='1302'
            else:
                middle=add(d,sub(f(sub(mul(2,M),T)),C(2)))
                blocks.append((d,middle,'1302',False))
                tail='2233'
        blocks.append((d if middle is None else middle,P,tail,False))
    def read(y,wrap):
        for sh in wrap:
            v=add(y,mul(sh,P))
            for low,up,word,old in blocks:
                delta=sub(v,low)
                assert all(n%4==0 for n in delta[:-1])
                dig=delta[-1]%4
                if dig>=len(word): continue
                rr=within(v,low,up)
                if old and not stable: rr+=(sub(sub(d,v),C(1)),)
                yield int(word[dig]),rr
    alt=add(c,add(C(1),u)) if stable else mul(-1,z)
    for a in range(4):
        x=add(f(Q),C(a))
        def ok(rows):
            return possible(tuple(sorted(rows)))
        def walk(i,vals,rows):
            if not ok(rows):return
            if i==len(deltas):
                if stable:
                    assert vals[1]!=vals[0]
                    return
                g,*v=vals
                actual=mex(v)
                if direction==-1 or r:
                    assert actual==g
                    return
                # In the r=0 branch, the false zeros occupy one residue
                # and one interval. A final witness handles t=2m.
                if high:
                    first=add(n,add(f(T),C(3))); end=add(n,add(mul(8,M),C(3)))
                else:
                    first=add(n,sub(f(M),C(1))); end=add(first,add(f(T),C(4)))
                congruent=sub(x,first)[-1]%4==0
                if g==0:assert actual==0
                if congruent:
                    if ok(rows+within(x,first,end)): assert g and actual==0
                    if ok(rows+(sub(sub(first,x),C(1)),)) or ok(rows+(sub(x,end),)):
                        assert not(g and actual==0)
                else:assert not(g and actual==0)
                if ok(rows+(sub(T,mul(2,M)),)+within(x,sub(P,C(2)),sub(P,C(1)))):
                    assert actual!=g
                return
            for v,rr in read(add(x,deltas[i]),[0] if i==0 else wraps):
                walk(i+1,vals+[v],rows+rr)
        for direction in ([1] if stable else [-1,1]):
            deltas=([Z,alt] if stable else [Z]+[mul(direction,s) for s in unit+[alt]])
            wraps=[-2,-1,0] if stable else [-1,0,1]
            walk(0,[],base)
    possible.cache_clear()
    print(("stable" if stable else "new"),r,high,k,"passed",flush=True)

if __name__=="__main__":
    for r in (2,1):
        verify_family(r,False,0,True)
    for r,high,k in product((0,1,3),(False,True),(0,1)):
        verify_family(r,high,k)
