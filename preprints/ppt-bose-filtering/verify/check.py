"""Independent checks for filtering/main.tex. Python standard library, no file inputs."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def put(entries, key, value):
    if value:
        entries[key] = entries.get(key, 0) + value
        if not entries[key]:
            del entries[key]


def rank(rows):
    pivots = {}
    for items in rows:
        row = dict(items)
        while row:
            j = min(row)
            scale = row[j]
            if j not in pivots:
                pivots[j] = {a: Q(v, scale) for a, v in row.items()}
                break
            for a, v in pivots[j].items():
                put(row, a, -scale*v)
    return len(pivots)


def psd_rank(matrix):
    """Exact sparse Schur elimination. The input is a dictionary of real entries."""
    rows = defaultdict(dict)
    for (i, j), value in matrix.items():
        assert value == matrix[j, i]
        if value:
            rows[i][j] = Q(value)
    count = 0
    while rows:
        i = min(rows, key=lambda j: len(rows[j]))
        pivot = rows.pop(i)
        if not pivot:
            continue
        value = pivot.pop(i, 0)
        assert value > 0, (i, value)
        count += 1
        for j, u in pivot.items():
            assert rows[j].pop(i) == u
            for k, v in pivot.items():
                put(rows[j], k, -u*v/value)
    return count


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def tensor(x, y):
    return tuple(a*b for a in x for b in y)


def proj(x):
    norm = dot(x, x)
    return {(i, j): Q(a*b, norm) for i, a in enumerate(x) for j, b in enumerate(x) if a*b}


def transpose(matrix, radix, digits, mask):
    """Swap selected row and column digits in the ordinary tensor-product basis."""
    positions = [radix**j for j in range(digits) if (mask >> j) & 1]
    changed = {}
    for (i, j), v in matrix.items():
        shift = sum(p*((j//p) % radix - (i//p) % radix) for p in positions)
        changed[i+shift, j-shift] = v
    return changed


def gram(xs):
    a, b, c = xs
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
              for i in range(3))
    return Q(det*det, prod(dot(x, x) for x in xs))


basis = [(1,0,0), (0,1,0), (0,0,1)]
frame = [basis[0], (1,-1,0), basis[2], (0,1,-1), (1,1,1)]
tiles = [(frame[i], frame[j]) for i,j in enumerate([1,2,3,0,4])]
d = Q(1,8192)
table = [(x, y, (1-d)/4 + d/9) for x, y in product(basis, repeat=2)]
table.extend((x, y, -(1-d)/4) for x,y in tiles)
L = sum(abs(c) for x,y,c in table)
eta = d/(9*L)
constant = (Q(1,6561)-5*d/9)*eta/(785*L)


def check_tiles():
    values = [gram(t) for t in combinations(frame, 3)]
    assert values == [Q(1,2),Q(1,4),Q(1,6),Q(1,2),Q(1,3),Q(2,3),Q(1,4),Q(2,3),Q(3,4),Q(1,6)]
    assert min(values) >= Q(1,12)
    assert min(values)*Q(4,9) >= Q(3,81)
    vectors = [tensor(x,y) for x,y in tiles]
    assert all(dot(u,v)==0 for u,v in combinations(vectors,2))
    P = {}
    for v in vectors:
        for key, value in proj(v).items():
            put(P,key,value)
    assert transpose(P,3,2,1) == P
    assert psd_rank(P)==5
    # Every matrix X in the two supports must satisfy PX=XP=0, and the
    # same equations for X^Gamma. Check the complex solution space directly.
    constraints = defaultdict(dict)
    for i, j in product(range(9), repeat=2):
        for cut in (0,1):
            (r,s), = transpose({(i,j):1},3,2,cut)
            for k in range(9):
                put(constraints[cut,0,k,s],9*i+j,P.get((k,r),0))
                put(constraints[cut,1,r,k],9*i+j,P.get((s,k),0))
    assert rank(constraints.values()) == 80
    tau, Y = {}, {}
    for x, y, c in table:
        for key, entry in proj(tensor(x,y)).items():
            put(tau,key,c*entry)
            put(Y,key,(c-eta*abs(c))*entry)
    expected = {(i,j): (Q(int(i==j))-P.get((i,j),0))*(1-d)/4+int(i==j)*d/9
                for i,j in product(range(9),repeat=2)}
    assert tau == {k:v for k,v in expected.items() if v}
    for cut in range(4):
        assert tau == transpose(tau,3,2,cut)
        assert psd_rank(transpose(Y,3,2,cut))==9
    assert sum(tau.get((j,i),0)*v for (i,j),v in P.items()) == 5*d/9
    assert constant == Q(18188,152399110779941265)
    print("Tiles Gram determinants", ", ".join(map(str,values)))
    print("Tiles joint support dimension 1. L =",L,"eta =",eta,"distance constant =",constant)
    return tau, P


def site(k,x):
    """Evaluate k=1,2 at their actual nodes. Fill all ordered slot coordinates."""
    # For k=2, sin^2 at the three nodes is 1/4, 1, 1/4.
    assert k in (1,2)
    s2 = [Q(1)] if k==1 else [Q(1,4),Q(1),Q(1,4)]
    weights = [1/(len(s2)*u)**2 for u in s2]
    beta = k*k + sum(weights)
    B, R = {}, {}
    words = list(product(range(4), repeat=k))
    for i, u in enumerate(words):
        for j, v in enumerate(words):
            h = k-u.count(0)
            if v.count(0)!=k-h:
                continue
            z = Q(prod(x[r-1] for r in u+v if r), dot(x,x)**h)
            if h==1:
                put(R,(i,j),z)
            coef = sum(w*s**h*(1-s)**(k-h) for s,w in zip(s2,weights))
            put(B,(i,j),z*(coef + (beta if h==0 else 0)))
    return B,R,{(0,0):k*k}


def check_full_source(a,b,tau,P):
    X = {}
    alpha = Q(1,4)
    t = (2+4/(eta*alpha))/alpha
    for x,y,c in table:
        B,R,V = site(a,x)
        C,S,U = site(b,y)
        for first,second,weight in [(B,C,eta*abs(c)),(R,S,c-eta*abs(c)),
                                     (V,C,t*abs(c)),(B,U,t*abs(c))]:
            for (i,j),v in first.items():
                for (r,s),w in second.items():
                    put(X,(i*4**b+r,j*4**b+s),v*w*weight)
    total = sum(v for (i,j),v in X.items() if i==j)
    assert total > 0
    # Check left-copy swaps alone. Conjugation by swaps would be insufficient.
    for n,offset in [(a,b),(b,0)]:
        if n==2:
            for (i,j),v in X.items():
                shift = 3*4**offset*((i//4**offset)%4-(i//4**(offset+1))%4)
                assert X[i+shift,j] == v
    ranks = [psd_rank(transpose(X,4,a+b,m)) for m in range(2**(a+b))]
    output = {}
    scale = 4**(b-1)
    for (i,j),v in X.items():
        ai,bi = divmod(i//scale,4)
        aj,bj = divmod(j//scale,4)
        if i%scale != j%scale or ai%4**(a-1) != aj%4**(a-1):
            continue
        ai //= 4**(a-1)
        aj //= 4**(a-1)
        if min(ai,aj,bi,bj):
            put(output,((ai-1)*3+bi-1,(aj-1)*3+bj-1),v)
    assert output == tau
    assert 1/total >= eta/(785*L*a*a*b*b)
    neg_reading = (Q(1,6561)-sum(P.get((j,i),0)*v for (i,j),v in output.items()))/total
    assert neg_reading >= constant/(a*a*b*b)
    print("Full 4-by-4 source", (a,b),"all cut ranks", ranks, "probability",1/total)


def node_coefficient(k,h):
    # Direct binomial expansion into pure powers of sin^2, no table recurrence.
    N = 2*k-1
    def total(j):
        if j == 0:
            return Q(N**4+2*N*N,3)
        if j == 1:
            return Q(N*N)
        return Q(N*comb(2*j-4,j-2),4**(j-2))
    vac = k*k+Q(N*N+2,3) if not h else 0
    return vac+sum((-1)**l*comb(k-h,l)*total(h+l) for l in range(k-h+1))/N**2


def check_local():
    count = 0
    for k in range(1,25):
        coeff = [node_coefficient(k,h) for h in range(k+1)]
        assert sum(comb(k,h)*v for h,v in enumerate(coeff)) <= 4*k*k
        assert sum(comb(k-1,h-1)*coeff[h] for h in range(1,k+1)) == 1
        for p in range(k+1):
            q = k-p
            # A principal representative per permutation orbit suffices,
            # because all other rows and columns are literal duplicates.
            diff, plus, minus = {}, {}, {}
            for a,b in product(range(p+1),range(q+1)):
                for c in range(p+1):
                    d2 = b+c-a
                    if not 0<=d2<=q:
                        continue
                    key = ((a,b),(c,d2))
                    w = {(0,0):2*k*k,(1,0):1,(0,1):1,(1,1):Q(1,2*k*k)}.get((a,b),0) if a==c else 0
                    s = int(a+d2==1)
                    put(diff,key,2*coeff[a+d2]-w)
                    put(plus,key,w+s)
                    put(minus,key,w-s)
            for M in (diff,plus,minus):
                psd_rank(M)
            count += 1
    print("Local 2B-W, W+R and W-R positive semidefinite at",count,"splits through k=24")


def check_star():
    # All components below are small Gaussian integers, exact in binary64.
    A = ((-1j,1j,1-1j),(-1+2j,-1,-2+2j),(-2,0,0))
    B = ((-1-1j,-1j,-1+2j),(1+2j,0,1-2j),(-2,-2,-2))
    def norm(x):
        return sum((u.conjugate()*u).real for u in x)
    assert [sum(norm(row) for row in M) for M in (A,B)]==[22,30]
    tr, g = 0, 0
    for x,y,c in [(u,v,72) for u,v in product(basis,repeat=2)]+[(u,v,-72//(dot(u,u)*dot(v,v))) for u,v in tiles]:
        U = [dot(row,x) for row in A]
        V = [dot(B[j],y) for j in (1,0,2)]
        r,s = norm(U),norm(V)
        off = sum((r*int(j==0)-2*U[0]*U[j].conjugate())*
                  (s*int(j==1)-2*V[j]*V[1].conjugate()) for j in range(3))
        tr += c*r*s
        g += c*(r*s-off.real)
    assert (tr,g) == (16576,-88)
    assert Q(int(tr),72*4*8**4)==Q(259,18432)
    assert Q(int(g),72*4*8**4)==Q(-11,147456)
    print("Star filtered Tiles trace and reading",int(tr),int(g))


if __name__ == "__main__":
    T,P = check_tiles()
    for a,b in product((1,2),repeat=2):
        check_full_source(a,b,T,P)
    check_local()
    check_star()
