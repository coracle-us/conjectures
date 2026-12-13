"""Standalone audit. All input below was transcribed from the typeset source.
Use Python 3. No local modules, external data, optimization flags, or floating point.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod

if not __debug__:
    raise RuntimeError("assertions required")

M17 = (
    "00000000+++++++++",
    "000+++++-0000++++",
    "0++-00++000++00++",
    "+0+--0-0+0+0+-00+",
)
T17 = (
    (0,4,5), (0,9,10), (0,13,14), (1,5,7), (1,9,11),
    (1,14,15), (2,3,5), (2,9,12), (2,14,16), (3,11,13),
    (4,12,15), (6,8,11), (6,10,15), (7,10,16), (7,8,12),
)
M22 = (
    "000000000+++++++++++++",
    "0000+++++----00000++++",
    "0+++--00000++-00++--00",
    "+-0+-0-0+-0-0--0-0-0-0",
)
T22 = (
    (6,7,8), (0,9,10), (0,14,15), (0,20,21), (1,10,11),
    (1,15,16), (2,5,7), (2,10,12), (2,15,17), (2,19,21),
    (3,4,7), (3,13,15), (3,18,21), (4,12,14), (4,17,20),
    (5,9,13), (11,14,18), (5,16,20), (6,12,16), (8,13,19),
)
L, R = (0,7,6,8), (5,14,11,18)
J = (1,0,0,0,0,1)
H17 = ((3,-2,-4,-4,-2,-4), (4,-2,-4,-4,-2,-3))
PARAMETERS = ((2,3,6,7), (4,4,7,9), (2,-6,9,11), (3,4,12,13))
READ = (0,9,10)
BIASES = (Fraction(726,4655), Fraction(6936,131075))


def columns(rows):
    assert len(rows) == 4 and len(set(map(len, rows))) == 1
    return tuple(tuple("-0+".index(c)-1 for c in col) for col in zip(*rows))


def pairs(indices):
    return tuple(combinations(indices, 2))


def edges(triples):
    return sorted({e for t in triples for e in pairs(sorted(t))})


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a,b in zip(x,y))


def wedge(x, y):
    return tuple(x[i]*y[j]-x[j]*y[i] for i,j in pairs(range(4)))


def pf(h):
    a,b,c,d,e,f = h
    return a*f - b*e + c*d


def rank(rows):
    # Rational rank using primitive integer echelon rows.
    pivots = {}
    for row in rows:
        r = list(row)
        for k,x in enumerate(r):
            if not x:
                continue
            if k not in pivots:
                g = gcd(*r)
                pivots[k] = tuple(y//g for y in r)
                break
            p = pivots[k]
            r[:] = [p[k]*a-x*b for a,b in zip(r,p)]
    return len(pivots)


def slack_and_counts(n, triples):
    # Recursively adjoin subsets in increasing index order, maintaining sets.
    minima, counts = [n]*(len(triples)+1), [0]*(len(triples)+1)
    def visit(start, size, union):
        for j in range(start,len(triples)):
            new = union.union(triples[j])
            slack = len(new)-size
            if slack < minima[size]:
                minima[size] = slack
                counts[size] = 0
            counts[size] += slack == minima[size]
            visit(j+1, size+1, new)
    visit(0,1,set())
    return minima[1:], counts[1:]


def connected(vertices, E):
    reached = {min(vertices)}
    while True:
        old = len(reached)
        for x,y in E:
            if x in vertices and y in vertices and (x in reached or y in reached):
                reached.update((x,y))
        if len(reached) == old:
            return reached == vertices


def relations(s, triples):
    # Exhaust small primitive signed dependencies, independently of any projection.
    rows = []
    for tr in triples:
        solutions = []
        for x,y,z in product((1,2), (-2,-1,1,2), (-2,-1,1,2)):
            if gcd(x,y,z) != 1:
                continue
            coefs = (x,y,z)
            if all(dot(coefs, r) == 0 for r in zip(*(s[i] for i in tr))):
                solutions.append(coefs)
        assert len(solutions) == 1, (tr, solutions)
        r = [0]*len(s)
        for i, value in zip(tr,solutions[0]):
            r[i] = value
        rows.append(r)
    return rows


def check_block(matrix, triples, n):
    s = columns(matrix)
    assert len(s) == n and len(triples) == n-2 and rank(s) == 4
    assert len(set(triples)) == n-2 and all(tuple(sorted(set(t))) == t and len(t)==3 for t in triples)
    valence = Counter(i for t in triples for i in t)
    assert set(valence) == set(range(n)) and min(valence.values()) == 2
    ms, ns = slack_and_counts(n, triples)
    assert ms == [2,3] + [4]*(9 if n==17 else 13) + [3]*(3 if n==17 else 4) + [2]
    print("labels",n,"degrees",list(map(valence.get,range(n))))
    print("minimum slack by size",ms,"number attaining each minimum",ns)
    E = edges(triples)
    assert len(E) == 3*(n-2)
    assert all(connected(set(range(n))-{x}, E) for x in range(n))
    W = {(i,j):wedge(s[i],s[j]) for i,j in pairs(range(n))}
    assert all(any(w) for w in W.values()) and all(dot(W[e],J)==0 for e in E)
    marked = []
    if n==22:
        assert set(L).isdisjoint(R) and rank([s[i] for i in L+R]) == 4
        for Q in (L,R):
            assert rank([s[i] for i in Q])==2
            assert all(dot(J, wedge(s[i],s[j]))==0 for i,j in pairs(Q))
            m = tuple(sorted(Q[1:]))
            assert m in triples
            assert all(len(set(t)&set(Q))<=1 for t in triples if t!=m)
            marked.append(m)
    for flags in product((0,1),repeat=len(marked)):
        removed = {m for m,f in zip(marked,flags) if f}
        retained = [tr for tr in triples if tr not in removed]
        Er = edges(retained)
        assert connected(set(range(n)),Er) and len(Er)==3*len(retained)
        r = rank(relations(s,retained))
        w = rank([W[e] for e in Er])
        assert r==n-4 and w==5
        print("removed",sorted(removed),"edges",len(Er),"relation rank",r,"wedge rank",w)
    return s


# Z[i] as explicit (real, imaginary) integer pairs.
ZERO = (0,0)
ONE = (1,0)


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def times(c,a):
    return (c*a[0],c*a[1])


def mul(a,b):
    x,y = a
    u,v = b
    return (x*u-y*v,x*v+y*u)


def conj(a):
    return (a[0],-a[1])


def br(a,b):
    return add(mul(a[0],b[1]),times(-1,mul(a[1],b[0])))


def ip(a,b):
    return add(mul(conj(a[0]),b[0]),mul(conj(a[1]),b[1]))


def norm2(v):
    return sum(x*x+y*y for x,y in v)


def all_brackets(cols):
    b = {(i,j):br(cols[i],cols[j]) for i,j in pairs(range(len(cols)))}
    assert all(x!=ZERO for x in b.values())
    return b


def tangent_dimension_upper(cols, E):
    # Jacobian of the actual determinants, without using the relation trick.
    # i -> 256 in F_65537. A modular nonzero minor certifies rank over Q(i).
    p = 65537
    assert (256**2+1)%p==0 and all(p%d for d in range(2,257))
    v = [tuple((x+256*y)%p for x,y in col) for col in cols]
    piv = {}
    for i,j in E:
        x,y = v[i]
        u,w = v[j]
        row = {2*i:w,2*i+1:-u,2*j:-y,2*j+1:x}
        row = {k:c%p for k,c in row.items() if c%p}
        while row:
            k = min(row)
            x = row[k]
            if k not in piv:
                inv = pow(x,-1,p)
                piv[k] = {h:(c*inv)%p for h,c in row.items()}
                break
            for h,c in piv[k].items():
                t = (row.get(h,0)-x*c)%p
                if t:
                    row[h] = t
                else:
                    row.pop(h,None)
    return 2*len(cols)-3-len(piv)


def check17(s):
    assert tuple(y-x for x,y in zip(*H17)) == J and pf(J)==1
    assert all(pf(h)==0 for h in H17)
    original = []
    for h,goal in zip(H17,((4,4,-2,-4,8,6),(3,3,-1,-3,7,6))):
        a,b,c,d,e,_ = h
        # Scale the second output coordinate by a to make both rows integral.
        m = ((0,a,b,c),(-a,0,d,e))
        assert wedge(*m) == tuple(a*x for x in h)
        cols = tuple(tuple((dot(r,u),0) for r in m) for u in s)
        bb = all_brackets(cols)
        p = {k:dot(h,wedge(s[k[0]],s[k[1]])) for k in bb}
        assert all(bb[e]==(a*p[e],0) for e in bb)
        assert tuple(p[e] for e in pairs(range(4)))==goal
        ratio = Fraction(p[0,1]*p[2,3],p[0,2]*p[1,3])
        assert tangent_dimension_upper(cols,edges(T17)) == 0
        print("17 nonzero pairs",len(p),"cross ratio",ratio,"tangent dimension 0")
        original.append(p)
    assert all(original[0][e]==original[1][e] for e in edges(T17))
    assert original[0]!=original[1]


def split(xyzw):
    x,y,z,w = xyzw
    return (w+x,y+z), (x,-z)


def check_frames(s):
    fs = ((1,0),(0,1),(-1,1),(1,1))
    assert [split(s[i]) for i in L]==[(f,ZERO) for f in fs]
    assert [split(s[i]) for i in R]==[(ZERO,f[::-1]) for f in fs]
    assert {i for i,v in enumerate(s) if split(v)[1]==ZERO}==set(L)
    for i,j in pairs(range(22)):
        (x,y),(p,q) = split(s[i])
        (r,t),(u,v) = split(s[j])
        assert x*v-y*u+p*t-q*r == dot(J,wedge(s[i],s[j]))


def spin(m,s):
    return tuple(add(mul(r[0],s[0]),mul(r[1],s[1])) for r in m)


def U(param,eps):
    u,v,t,d = param
    assert u*u+v*v+t*t==d*d
    m = (((u,eps*t),(v,0)),((v,0),(-u,eps*t)))
    assert br(*m)==(-d*d,0) and ip(*m)==ZERO and all(norm2(r)==d*d for r in m)
    return m


def local(s,parity,param,eps,base=((1,5),(3,2))):
    mat = U(param,eps)
    def A(z):
        return tuple((dot(row,z[::-1] if parity else z),0) for row in base)
    def column(z):
        a,b = split(z)
        return tuple(add(times(param[-1],x),y) for x,y in zip(A(a),spin(mat,A(b))))
    return tuple(map(column,s))


def bloch(v):
    ((a,b),(c,d)) = v
    return 2*(a*c+b*d), 2*(a*d-b*c), a*a+b*b-c*c-d*d


def cyclic(cols,tr):
    # Direct tensor coordinate sum against the left shift of the ket.
    a,b,c = [cols[i] for i in tr]
    amp = {(x,y,z):mul(mul(a[x],b[y]),c[z]) for x,y,z in product((0,1),repeat=3)}
    value = ZERO
    for (x,y,z),ket in amp.items():
        value = add(value,mul(conj(amp[y,z,x]),ket))
    assert value==mul(ip(a,b),mul(ip(b,c),ip(c,a)))
    denom = prod(map(norm2,(a,b,c)))
    (i,j,k),(l,m,n),(p,q,r) = map(bloch,(a,b,c))
    assert i*(m*r-n*q)-j*(l*r-n*p)+k*(l*q-m*p)==4*value[1]
    return Fraction(value[1],denom)


def check_local(s):
    E = edges(T22)
    for parity in (0,1):
        sets = [local(s,parity,PARAMETERS[0],e) for e in (1,-1)]
        assert sets[1]==tuple(tuple(map(conj,v)) for v in sets[0])
        p,q = map(all_brackets,sets)
        assert all(p[e]==q[e] and p[e][1]==0 for e in E) and p!=q
        for (i,j),(_,b) in p.items():
            assert b == 7*6*(-13)*(-1)**parity*dot(J,wedge(s[i],s[j]))
        assert cyclic(sets[0],READ)==BIASES[parity]>Fraction(1,20)
        assert cyclic(sets[1],READ)==-BIASES[parity]
        assert all(tangent_dimension_upper(c,edges([t for t in T22 if t not in ((6,7,8),(11,14,18))]))==0 for c in sets)
        print("22 A parity",parity,"nonzero pairs",len(p),"signed reading +/-",BIASES[parity],"tangent dimension 0")


def chain(s,params,word,base=((1,5),(3,2))):
    assert len(params)==len(word)
    common = prod(q[-1] for q in params)
    den = 1
    earlier = []
    cols = []
    triples = []
    readings = []
    previous = {}
    for j,(q,e) in enumerate(zip(params,word)):
        den *= q[-1]
        block = local(s,j%2,q,e,base)
        lookup = dict(zip(L,(previous[i] for i in R))) if j else {}
        for i,v in enumerate(block):
            for m in reversed(earlier):
                v = spin(m,v)
            v = tuple(times(common//den,c) for c in v)
            if i in lookup:
                assert cols[lookup[i]]==v
            else:
                lookup[i] = len(cols)
                cols.append(v)
        for tr in T22:
            if (j and tr==(6,7,8)) or (j+1<len(params) and tr==(11,14,18)):
                continue
            triples.append(tuple(lookup[x] for x in tr))
        readings.append(tuple(lookup[x] for x in READ))
        previous = lookup
        earlier.append(U(q,e))
    E = edges(triples)
    assert len(cols)==18*len(word)+4 and len(triples)==len(cols)-2 and len(E)==3*len(triples)
    assert len(set().union(*readings))==3*len(word) and all(tr in triples for tr in readings)
    return cols,E,readings


def check_four(s):
    edge_arrays,full_arrays,lengths = set(),set(),set()
    assert prod(q[-1] for q in PARAMETERS)==9009
    for word in product((1,-1),repeat=4):
        cols,E,readings = chain(s,PARAMETERS,word)
        assert len(E)==222 and len(cols)==76
        b = all_brackets(cols)
        assert len(b)==2850 and all(b[x][1]==0 for x in E)
        edge_arrays.add(tuple(b[x] for x in E))
        full_arrays.add(tuple(b.values()))
        lengths.add(tuple(map(norm2,cols)))
        assert tangent_dimension_upper(cols,E)==0
        if word==(1,1,1,1):
            print("four-block positive readings, illustrative parameters",list(map(str,(cyclic(cols,tr) for tr in readings))))
    assert (len(edge_arrays),len(full_arrays),len(lengths))==(1,16,1)
    print("four blocks, denominator 9009, 16 distinct bracket arrays. Common 222 edges and 76 squared norms. All tangent dimensions 0.")


def audit():
    s = check_block(M17,T17,17)
    check17(s)
    s = check_block(M22,T22,22)
    check_frames(s)
    check_local(s)
    check_four(s)
    print("All finite manuscript checks passed.")


# Additional results proposed in REVIEW.md. Independent of the original checks.
def sharpen_measurement(s):
    tr = (0,14,15)
    assert tr in T22 and not any(l in tr and r in tr for l,r in zip(L,R))
    for parity in (0,1):
        q = (0,-4,3,5)
        plus,minus = [local(s,parity,q,e) for e in (1,-1)]
        p,conjugate = map(all_brackets,(plus,minus))
        assert p!=conjugate and all(p[e]==conjugate[e] for e in edges(T22))
        a,b,c = [plus[j] for j in tr]
        val = mul(ip(a,b),mul(ip(b,c),ip(c,a)))
        den = norm2(a)*norm2(b)*norm2(c)
        mean = cyclic(plus,tr)
        assert mean == Fraction(val[1],den) == -cyclic(minus,tr)
        assert mean == (Fraction(384,1625),Fraction(10584,47125))[parity]
        assert mean > Fraction(2,9)
        prob0 = (1+2*Fraction(val[0],den))/3
        bias2 = 4*mean**2/3
        assert bias2 > Fraction(1,16)
        radicand = (1-prob0)**2 - bias2
        margin = (Fraction(9,10)-prob0)**2-radicand
        assert 0<prob0<Fraction(9,10) and radicand>=0 and margin>0
        print("parity",parity,"raw mean",mean,"zero probability",prob0,"squared test margin",margin)


def ring_check(s,delta):
    # Compute in Z[x_j]/(x_j^2-delta_j) using squarefree monomials indexed by bitsets.
    # A nonzero iterated norm proves the element is a unit over Q, even with nilpotents.
    k = len(delta)
    size = 1<<k
    factor = [prod(d for j,d in enumerate(delta) if (m>>j)&1) for m in range(size)]
    def monomial(c,m=0):
        return (0,)*m+(c,)+(0,)*(size-1-m)
    def plus(a,b):
        return tuple(i+j for i,j in zip(a,b))
    def scale(c,a):
        return tuple(c*i for i in a)
    def multiply(a,b):
        r = [0]*len(a)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:
                        r[i^j] += x*y*factor[i&j]
        return tuple(r)
    def norm(a,j):
        if not j:
            return a[0]
        h = len(a)//2
        p,q = a[:h],a[h:]
        return norm(plus(multiply(p,p),scale(-delta[j-1],multiply(q,q))),j-1)
    def bracket(a,b):
        return plus(multiply(a[0],b[1]),scale(-1,multiply(a[1],b[0])))
    def act(M,v):
        return tuple(plus(multiply(x,v[0]),multiply(y,v[1])) for x,y in M)
    data = []
    for j,d in enumerate(delta):
        # Stereographic parameters a=m/r, b=1/r
        m,r = 2*j+1,17+6*j
        u,v,w,den = 2*m*r,r*r-m*m+d,2*r,r*r+m*m-d
        assert den>0 and u*u+v*v-d*w*w==den*den
        wx = monomial(w,1<<j)
        M = ((plus(wx,monomial(u)),monomial(v)),(monomial(v),plus(wx,monomial(-u))))
        assert bracket(*M)==monomial(-den*den)
        data.append((M,den))
    common = prod(den for _,den in data)
    den = 1
    merged, E, prev = [],set(),{}
    for j,(M,q) in enumerate(data):
        den *= q
        def transform(z):
            return tuple(monomial(dot(row,z[::-1] if j%2 else z)) for row in ((1,5),(3,2)))
        lookup = dict(zip(L,(prev[i] for i in R))) if j else {}
        for i,col in enumerate(s):
            a,b = map(transform,split(col))
            v = tuple(plus(scale(q,t),r) for t,r in zip(a,act(M,b)))
            for earlier,_ in reversed(data[:j]):
                v = act(earlier,v)
            v = tuple(scale(common//den,t) for t in v)
            if i in lookup:
                assert merged[lookup[i]]==v
            else:
                lookup[i]=len(merged)
                merged.append(v)
        for tr in T22:
            if (j and tr==(6,7,8)) or (j+1<k and tr==(11,14,18)):
                continue
            E.update(pairs(sorted(lookup[i] for i in tr)))
        prev = lookup
    assert len(merged)==18*k+4 and len(E)==3*(18*k+2)
    coords = []
    for i,j in pairs(range(len(merged))):
        q = bracket(merged[i],merged[j])
        assert norm(q,k)!=0,(delta,i,j)
        if (i,j) in E:
            assert not any(q[1:])
        coords.append(q[1:])
    # Stronger than generation as an algebra. The coordinates span all nonconstants.
    r = rank(coords)
    assert r==size-1,(delta,r)
    print("extension parameters",delta,"all",len(coords),"brackets units, edge scalars",len(E),"nonconstant rank",r)


def extensions():
    print("Additional checks outside the reviewed manuscript")
    s = columns(M22)
    for parity in (0,1):
        c = local(s,parity,(0,1,0,1),1)
        assert len(all_brackets(c))==231
        assert tangent_dimension_upper(c,edges(T22))==1
    print("circle center, both parities, 231 nonzero pairs each, Jacobian tangent dimension at most 1")
    sharpen_measurement(s)
    for delta in ((1,1,1,1),(0,0,0,0),(0,0,1,1),(2,3,-1,5)):
        ring_check(s,delta)
    print("Additional checks passed.")


if __name__ == "__main__":
    audit()
    extensions()
