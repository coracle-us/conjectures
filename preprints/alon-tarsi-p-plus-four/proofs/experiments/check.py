"""Exact cross-checks for the odd offset four. Needs only Python >= 3.9."""
import sys
from pathlib import Path
import re
from math import comb, factorial
from collections import Counter
import alphabet
import direct
import digits
import tri
import wick

if not __debug__:
    raise RuntimeError("Run without -O, the checks use assertions.")

def euler_reduction(N):
    """Check the two univariate polynomials for every coefficient, not a truncation.

    Write h=1-2t, q=1-6t and D=h^2+u. Put N(t,u)/D^9 = sum_j M_j(t)/D^j.
    In q exp(24t) times the final EGF, D^(-j-1) has image
       h^(-2) (-q/t)^j (F(X)-sum_{i<j} i! X^i)/j!,
       X=-t/(q h^2), F(X)=sum_{i>=0} i! X^i.
    Treat F as an indeterminate. Clear denominators by 8! t^8 h^18.
    """
    h, q = [1,-2], [-1,6]  # q in this code is the polynomial -q in the formula
    d = factorial(8)
    def add(dst,c,k,*factors):
        for i,b in enumerate(digits.mul(*factors)):
            dst[i+k] += c*b
    M = [Counter() for _ in range(10)]
    for (a,b),v in N.items():
        assert 0<=b<=9
        for i in range(b+1):
            add(M[9-i], v*comb(b,i)*(-1)**(b-i), a, *([h]*(2*(b-i))))
    M = [[m[i] for i in range(max(m,default=0)+1)] for m in M]
    const, linear = Counter(), Counter()
    add(const, d, 8, M[0], *([h]*18))
    for j in range(9):
        c = d//factorial(j)
        add(linear, c, 8-j, M[j+1], *([q]*j+[h]*16))
        for i in range(j):
            add(const,-c*factorial(i),8-j+i,M[j+1],*([q]*(j-i)+[h]*(16-2*i)))
    add(linear,-2*d,5,[1,2],digits.A,*([h]*16))
    add(const,d,5,[1,2],digits.B,*([h]*12))
    assert not any(linear.values()) and not any(const.values())

def main():
    print(sys.version.split()[0])
    alphabet.verify()
    N,compressed=wick.numerator(True)
    assert len(N)==145
    folder=Path(__file__).resolve().parents[1]/'lean'/'PlusFour'
    src=(folder/'Numerator.lean').read_text()
    matches=re.findall(r'⟨(\d+),(\d+),(-?\d+)⟩',src)
    assert len(matches)==len(N)
    assert {(int(a),int(b)):int(c) for a,b,c in matches}==N
    euler_reduction(N)
    print("145 numerator coefficients and both Euler polynomials verified")
    m=100
    # Independently use unweighted division of series, the two differential
    # recurrences, and the scalar factorial differential equation.
    values=wick.exact(m,N)
    triangle=tri.triangle(m)
    P=digits.coeffs(m)
    for n in range(m+1):
        assert values[n]==tri.b(n,N,triangle)==digits.compute_B(n,P)
        if n<=6:
            v=direct.direct(n)
            assert v==values[n]
            print("direct B",n,v)
    print("all three evaluations agree through",m)
    # Independent signed counts from the published tables, not proof inputs.
    at={9:2086844497920,11:9904985329671708711321600,
        15:-3995849544144290115745505286477796810240248915853049856000000}
    exact=(folder/'Exact.lean').read_text()
    for p in [5,7,11,47,53,61,73,89]:
        n=p+4
        assert f'run rows {n} vacuum =\n    ({values[n]} : ℤ)' in exact
        assert values[n]%p==0
        b=values[n]//p%p
        r=(-1)**(n*(n-1)//2)*values[n]*pow(96,-1,p*p) % (p*p)
        assert (b,r//p)==digits.digit(p,P)
        if n in at:
            assert r==at[n]%(p*p)
        else:
            assert r!=0
        print(f"n={n:2d}  p={p:2d}  B/p mod p={b:2d}  AT mod p^2={r:4d}")
    print("all checks passed")
if __name__=='__main__':main()
