"""Exact-integer checks for the finite recurrence and the first stable width.

Run python3 -B experiments/recur.py. No floating point, no imports beyond
the standard library. The proof of the inequalities does not use this file.
"""
from functools import lru_cache
from itertools import accumulate
from math import comb, factorial, prod


def vp(x, p):
    assert x > 0 and p >= 2
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


@lru_cache(None)
def f(n, p):
    assert n >= 0
    return n//p + f(n//p, p) if n >= p else 0


@lru_cache(None)
def mu(r, k, p):
    assert k > 0
    q, v = p, 0
    while q <= r+k-1:
        v += max(0, (r+k-1)//q - (k-1))
        q *= p
    return v


def rising(r, k, p):
    return f(r+k-1, p)-f(r-1, p)


@lru_cache(None)
def stable(r, p):
    return sum(rising(i+1, i//(p-1), p) for i in range(r))


def threshold(r, p):
    return r-1 + f((r-1)//(p-1), p)


def necessary(r, p):
    a = (r-1)//(p-1)
    return a + f(a, p)


def penalty(r, m, p):
    return sum(max(0, threshold(i+1, p)-m) for i in range(r))


@lru_cache(None)
def recurrence(r, m, p):
    if m == 0 or r == 0:
        return 0
    b = recurrence(r, m-1, p)
    a = recurrence(r-1, m-1, p)
    interior = recurrence(r-1, m, p)+rising(r, m, p)
    return min([interior] + [
        mu(r, k, p) + max(b, a+rising(r, k, p)) for k in range(1, m)
    ])


def witness(n):
    m, r = len(n)-1, sum(n)
    return prod((factorial(r+j)//factorial(q+j))*factorial(n[j])**(m-j)
                for j,q in enumerate(accumulate(n)))


def best(r, m, p):
    """Minimum among all sequences n0,...,nm of sum r, with one minimizer."""
    @lru_cache(None)
    def rec(j, left):
        if j == m:
            return (0, (left,))
        candidates = []
        for a in range(left+1):
            rem = left-a
            x,y = rec(j+1, rem)
            t = (m-j)*f(a,p)+f(r+j,p)-f(r-rem+j,p)
            candidates.append((x+t, (a,)+y))
        return min(candidates)

    val, n = rec(0,r)
    assert sum(n) == r and len(n) == m+1
    assert vp(witness(n), p) == val
    return val, n


def primes(n):
    return [p for p in range(2,n+1) if all(p%a for a in range(2,p))]


def stable_divisor(r):
    den = factorial(r)
    num = prod(p**stable(r,p) for p in primes(r))
    assert num % den == 0
    return num//den


def run():
    # Check both forms of U, the delay witness, all terms of the linear
    # estimate against the recurrence, and the two cutoff inequalities.
    count = 0
    for p in primes(43):
        for r in range(1,73):
            t = p-1
            a, b = divmod(r-1, t)
            b += 1
            u = stable(r,p)
            assert u == sum(f(r+j,p)-f(b+p*j,p) for j in range(a))
            assert u <= comb(r,2)
            if p == 2:
                assert u == comb(r,2)
            lo, hi = necessary(r,p), threshold(r,p)
            assert lo <= hi <= threshold(r,2)
            if a >= 2:
                n = [p+b] + [t]*(a-2) + [t-1] + [0]*(lo-a)
                assert len(n) == lo and sum(n) == r
                assert vp(witness(n), p) == u-1
            for m in range(1, hi+2):
                z = recurrence(r,m,p)
                assert z <= u
                assert z >= u-penalty(r,m,p)
                assert z >= min(u,f(r,p)+m-1)
                if m < lo:
                    assert z < u
                if m >= hi:
                    assert z == u
                count += 1
    print("checked",count,"prime-degree-width triples for recurrence and stability")
    print("degree  first simultaneous width  normalized stable divisor")
    for r in range(2,21):
        print(r, threshold(r,2), stable_divisor(r))

    # Certified interval for all widths before stabilization, including
    # the first gaps. The two sides are derived independently.
    count = 0
    for r in range(2,16):
        for p in primes(r):
            for m in range(1, threshold(r,p)+1):
                lb = recurrence(r,m,p)
                ub,n = best(r,m,p)
                assert lb <= ub
                count += 1
                if lb != ub:
                    print("gap p r m lower upper chain", p,r,m,lb,ub,n)
                    assert r >= 14
                if r == 8 and p == 2:
                    print("sample p r m lower upper",p,r,m,lb,ub)
    print("checked",count,"intervals through degree 15")
    print("At p=2, r=8, m=10 the delay chain has valuation",
          vp(witness((3,1,1,1,1,1,0,0,0,0,0)),2))
    assert stable_divisor(6) == 6144


if __name__ == "__main__":
    run()

