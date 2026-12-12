"""Independent row data from the five slots, including the frozen one."""
from pathlib import Path
from itertools import product,combinations
from math import factorial as fac,prod
from collections import Counter
I=range(5)
def free(i):return sum(1<<(j+(j>0)) for j in range(4) if i>>j&1)
ords=[free(i)+2 for i in range(16)]+[free(i) for i in (1,2,4,7,8,11,13,14,3,12,5,10,9,6,15,0)]
def data():
    for c in product(range(2),range(3),range(4),range(5)):
        g=(0,)+c
        if not all(g[g[x]]==g[x] for x in I):continue
        parts=sorted([sum(1<<j for j in I if g[j]==a) for a in set(g)],key=ords.index)
        word=[j for b in parts for j in I if b>>j & 1]
        eps=(-1)**sum(x>y for x,y in combinations(word,2))
        def wt(b):
            k=bin(b).count('1')-1
            return (-1)**k*fac(k)
        mu= -prod(map(wt,parts)) if 1 not in parts else 0
        mark=ords.index(parts[0])
        odd=tuple(ords.index(b) for b in parts[1:] if ords.index(b)<24)
        E=tuple(int(ords[i] in parts) for i in (30,24,25,26,27,28,29))
        yield mark,mu,eps,odd,E

def terms():
    L=list(data())
    for (a,g,s,u,x),(b,_,t,v,y) in product(L,L):
        if a==b and g:
            yield g*s*t,u,v,x,y

def fmt(t):return '(%d,(%d,%d),(%d,%d),(%d,%d))'%t
def printlean():
    print('def table : List Data := [')
    print(',\n'.join('  ⟨%d,%d,%d,%s,%s⟩'%(m,g,s,list(l),fmt(v)) for m,g,s,l,v in data())+']')
def verify():
    from odd4 import build, unpack
    def ids(u):return tuple(i+16 for i in range(8) if u>>i&1)
    def vec(u):
        x=unpack(u);return (x[-1],)+x[:-1]
    V=Counter((z,ids(l),ids(r),vec(x),vec(y)) for (l,r,x,y),z in build().items())
    R=Counter((z,l,r,u,v) for z,l,r,u,v in terms() if l or r)
    assert V==R, (V-R,R-V)
    print('agrees with marker-free expansion:',len(R),'terms')
if __name__=='__main__':
    import sys
    if 'lean' in sys.argv:printlean()
    else:verify()

