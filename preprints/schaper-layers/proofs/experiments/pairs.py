"""Verify the two hand examples directly, without differential identities."""
from itertools import permutations
from math import factorial, prod
from functools import lru_cache

def signature(p):
    return (-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:])

def check(g, values):
    # s is the row-by-row filling and t places each label at g(row)[column].
    m = max(map(len,g))
    M = [0]*(m*m)
    for p in g:
        assert sorted(p) == list(range(len(p)))
        for i,j in enumerate(p):
            M[m*i+j] += 1
    # Smallest row first. Distinguishable row occurrences matter.
    sizes = sorted(map(len,g))

    @lru_cache(None)
    def solve(d, B):
        if d == len(sizes):
            assert not any(B)
            return 1,1
        total = unsigned = 0
        for p in permutations(range(sizes[d])):
            cells = [m*i+j for i,j in enumerate(p)]
            if all(B[k] for k in cells):
                T = list(B)
                for k in cells: T[k] -= 1
                x,y = solve(d+1,tuple(T))
                total += signature(p)*x
                unsigned += y
        return total,unsigned

    coeff,count = solve(0,tuple(M))
    sign = prod(map(signature,g))
    fact = prod(map(factorial,M))
    gram = sign*coeff*fact
    v = 0
    while gram and gram % 3**(v+1) == 0: v += 1
    assert (sign,coeff,count,fact,gram,v) == values
    print("shape",tuple(reversed(sizes)))
    for i in range(m): print(" ", *M[i*m:(i+1)*m])
    print("relative sign",sign,"coefficient",coeff,"unsigned",count,
          "factorial",fact,"pairing",gram,"valuation",v)

assert __debug__
check([tuple(reversed(range(k))) for k in (5,5,4,4,3,3,3)],
      (-1,-1,1,110592,110592,3))
check([(0,1,2,3,4)] + [(0,1,2),(1,2,0),(2,0,1)]*2,
      (1,-1680,3360,13824,-23224320,4))

