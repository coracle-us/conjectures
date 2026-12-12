from odd4 import *
R=[(j>>1 | i<<6,1 + (u<<3) + (v<<38),z) for (j,i,u,v),z in build().items() if not i&1]+[(129<<i,0,1) for i in range(7)]
def edge(mask):return [e for e in R if e[0]&mask==e[0]]
def tryorder(order,typ=0,verbose=True):
    info=Counter()
    @lru_cache(None)
    def go(mask):
        if not mask:return {0:1},1
        k=next(i for i in order if (mask>>i)&1)
        if typ:k=min((i for i in order if mask>>i&1),key=lambda i:sum(bool(b>>i&1) for b,_,_ in edge(mask)))
        P=Counter()
        terms=0
        for b,w,z in edge(mask):
            if b>>k&1:
                t=mask^b
                P1,s=go(t)
                terms+=s
                sgn=sign(b&127,t&127)*sign(b>>7,t>>7)
                for x,h in P1.items():
                    P[x+w]+=sgn*z*h
                info['edges']+=1
                info['products']+=len(P1)
        Q={k:v for k,v in P.items() if v}
        info['terms']+=len(Q)
        info['prered']+=len(P)
        info['states']+=1
        return Q,terms
    poly,t=go(16383)
    if verbose:print(order,typ,len(poly), t,info)
    return poly,info
tri=[6,2,4,5,0,1,3]
ordering=[i+j for i in tri for j in [0,7]]
if __name__=="__main__":
    for order in [list(range(14)),ordering,tri+[x+7 for x in tri],list(reversed(ordering))]:
        for typ in (0,1):tryorder(order,typ)
    P=tryorder(ordering,0)[0]
    for e in range(8):
        V={(unpack(w>>3),unpack(w>>38)):z for w,z in P.items() if w&7==e}
        print(e,len(V),max(max(a+b) for a,b in V),max(abs(z) for z in V.values()),sum(abs(z) for z in V.values()))
