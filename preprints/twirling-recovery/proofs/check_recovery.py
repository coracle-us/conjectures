"""Deterministic recovery checks. Python 3.9+ standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement as cwr, product
from math import isqrt, prod


def design():
    # Pair frequencies of fourth roots, fixing the irrelevant global phase.
    # Matrix element (ij,kl) means P_ik P_jl.
    for d in range(2, 6):
        phases = [(0,)+x for x in product(range(4), repeat=d-1)]
        for i,j,k,l in product(range(d), repeat=4):
            cnt = Counter((z[i]+z[j]-z[k]-z[l]) % 4 for z in phases)
            assert cnt[1] == cnt[3]
            numerator = Q(cnt[0] - cnt[2], len(phases)) + int(i==j==k==l)
            assert numerator == int(i==k and j==l) + int(i==l and j==k)
    print("POVM second moments exact for d=2,3,4,5")


# Quaternion monomials represent Haar rotations of the Bloch sphere.
# R[a,b] sends the b-th Pauli axis to a column in the output frame.
ROT = (
    ((1,0,0),(1,1,1),(-1,2,2),(-1,3,3)),
    ((2,1,2),(-2,0,3)), ((2,1,3),(2,0,2)),
    ((2,1,2),(2,0,3)),
    ((1,0,0),(-1,1,1),(1,2,2),(-1,3,3)),
    ((2,2,3),(-2,0,1)),
    ((2,1,3),(-2,0,2)), ((2,2,3),(2,0,1)),
    ((1,0,0),(-1,1,1),(-1,2,2),(1,3,3)),
)
DEN = prod(range(4,15,2))   # common denominator for <=6 rotation entries


@cache
def polynomial(indices):
    if not indices:
        return {(0,0,0,0):1}
    acc = defaultdict(int)
    for exp, c in polynomial(indices[:-1]).items():
        for coef,a,b in ROT[indices[-1]]:
            e = list(exp)
            e[a] += 1
            e[b] += 1
            acc[tuple(e)] += coef*c
    return {e:c for e,c in acc.items() if c}


@cache
def moment(indices):
    # Even monomials on S^3 by normalizing four independent Gaussians.
    return (DEN//prod(range(4,2*len(indices)+3,2))) * sum(
        c * prod(prod(range(1,k,2)) for k in e)
        for e,c in polynomial(indices).items() if all(k%2==0 for k in e))


def posterior():
    # d=n=2, h=M=4, m=1. The POVM is uniform on +/- x,y,z.
    assert moment(()) == DEN
    assert all(moment((a,b))*3==DEN*(a==b) for a,b in product(range(9),repeat=2))
    T = {k:[[Q(0) for _ in range(3**k)] for _ in range(3**k)] for k in (1,2)}
    total = Q(0)
    for y in product(range(6),repeat=4):
        # Unnormalized likelihood 6^4 P(y|R) for directions z,-z,x,-x.
        terms = [((),1)]
        for outcome,axis,sign in zip(y, (2,2,0,0), (1,-1,1,-1)):
            terms += [(indices+(3*(outcome//2)+axis,), c*sign*(-1)**(outcome%2))
                      for indices,c in terms]
        def integrate(extra):
            return sum(c*moment(tuple(sorted(indices+extra))) for indices,c in terms)
        mass = integrate(())
        assert mass>0
        total += Q(mass,6**4*DEN)
        for k in T:
            # Decoder correction acts by transpose, using independent posterior draw.
            basis = list(product(range(3),repeat=k))
            B = [[integrate(tuple(3*r+s for r,s in zip(row,col)))
                  for col in basis] for row in basis]
            for i,j in product(range(len(basis)), repeat=2):
                T[k][i][j] += Q(sum(row[i]*row[j] for row in B), mass*6**4*DEN)
    assert total == 1
    for k,H in T.items():
        assert all(H[i][j]==H[j][i] for i,j in product(range(len(H)),repeat=2))
    C,D = T[1], T[2]
    assert all(C[i][j]==0 for i,j in product(range(3),repeat=2) if i!=j)
    assert C[0][0]==C[2][2] > C[1][1] > 0
    # R^{tensor 2} fixes sum of basis vectors e_i x e_i on every draw.
    assert all(sum(row[4*j] for j in range(3))==int(i%4==0)
               for i,row in enumerate(D))
    # Opposite GHZ signs are Bell states with XX,YY,ZZ eigenvalues as below.
    bell = ((1,-1,1),(-1,1,1),(1,1,-1),(-1,-1,-1))
    probs = []
    for corr in bell:
        result = [sum(row[4*j]*corr[j] for j in range(3)) for row in D]
        assert all(result[i]==0 for i in range(9) if i%4)
        probs.append([(1+sum(b[i]*result[4*i] for i in range(3)))/4 for b in bell])
        assert sum(probs[-1])==1 and min(probs[-1])>=0
    assert probs[-1]==[0,0,0,1]
    # Charge distribution p=(0,1/4,1/2,1/4,0), so A=1/4 for n=2.
    tv = sum(abs(x-y) for x,y in zip(*probs[:2]))/2
    assert 0 < tv <= Q(1,4)
    print("Haar d=n=2 M=4, all 1296 posterior records, exact total",total)
    print("recovered one-site Pauli multipliers",*(C[i][i] for i in range(3)))
    print("recovered GHZ+ Bell probabilities",*(str(x) for x in probs[0]))
    print("opposite signs recovered trace distance",tv,"<= 1/4")


def charge():
    count = 0
    scale = 10**24
    for M in range(13):
        for qs in cwr(range(5), M):
            # q_i = qs[i]/4, polynomial integer numerator.
            p = [1]
            for q in qs:
                p = [(4-q)*a+q*b for a,b in zip(p+[0],[0]+p)]
            assert sum(p)==4**M
            for n in range(2,M+3):
                # Upper rational enclosure at each radical using integer sqrt.
                upper = Q(sum(1+isqrt(scale**2*a*b-1) for a,b in zip(p,p[n:]) if a*b),
                          scale*4**M)
                assert upper <= 1-Q(n*n, 2*(M+n*n))
                if n>M:
                    assert upper==0
                else:
                    # Optimized exponential tilt with exp(t)=(M+n)/(M-n).
                    sq_bound = Q(M**(2*M), (M-n)**(M-n) * (M+n)**(M+n))
                    assert upper**2 <= sq_bound
                    assert sq_bound <= (1-Q(n*n, 2*(M+n*n)))**2
                count += 1
    print("charge shifts passed",count,"including non-i.i.d. products and zero support")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    design()
    posterior()
    charge()
