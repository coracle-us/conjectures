"""Brute force from the definition, practical up to order six."""
from itertools import permutations
from functools import lru_cache
def direct(n):
    # signed sum with first row id, three derangements, and one supported permutation
    L=list(permutations(range(n)))
    q=lambda perm: (-1)**sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
    perms={sum(1<<(i*n+x) for i,x in enumerate(t)):q(t) for t in L}
    identity=next(iter(perms))
    R={x:v for x,v in perms.items() if not x&identity}
    @lru_cache(None)
    def det(mask):return sum(v for t,v in perms.items() if t&mask==t)
    def rec(z,m):
        if m==0:return det(z)
        return sum(a*rec(z|t,m-1) for t,a in R.items() if not z&t)
    return rec(identity,3)

