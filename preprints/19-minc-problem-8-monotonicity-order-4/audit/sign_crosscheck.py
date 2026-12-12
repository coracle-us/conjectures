"""Independent sign-sum polarization and direct recomputation after all splits.
Uses the standalone direct verifier for faces, flags and baseline comparison.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations_with_replacement as cwr, combinations
from math import prod
import verify_flags as v

signs = [(1,)+s for s in product([-1,1],repeat=3)]
weights = [(prod(s)*prod(t),sum(s)*sum(t)) for s in signs for t in signs]
matrices, num, signature = [], {}, []
def register(X):
    if X not in num:
        num[X] = len(matrices)
        matrices.append(X)
        signature.append((sum(X[0:4]),
                          [sum(x*a*b for x,(a,b) in zip(X,product(s,t)))
                           for s in signs for t in signs]))
    return num[X]

ids = {f:register(tuple(x)) for f,x in v.rays.items()}

@lru_cache(None)
def pol(a,b,c,d):
    (ra,A),(rb,B),(rc,C),(rd,D) = (signature[t] for t in (a,b,c,d))
    z = 0
    for (q,h),x,y,u,w in zip(weights,A,B,C,D):
        z += q*(16*x*y*u*w - h*((ra*y+rb*x)*u*w+(rc*w+rd*u)*x*y))
    assert z%64 == 0
    return z//64

@lru_cache(None)
def compare(f,g,h,k):
    direct = v.polar(f,g,h,k)
    signs = pol(ids[f],ids[g],ids[h],ids[k])
    assert direct == signs
    return direct

@lru_cache(None)
def iszero(i):
    X = matrices[i]
    r = sum(X[:4])
    if all(4*x==r for x in X):
        return True
    if not all(2*x in (0,r) for x in X):
        return False
    # Independently distinguish a single eight-cycle from two disjoint squares.
    return len(set(X[i:i+4] for i in range(0,16,4))) == 4

leaves, splits, zeros = Counter(), Counter(), Counter()
def recompute(ray, depth, coeff=None):
    if coeff is None:
        coeff = [pol(*t) for t in cwr(ray,4)]
    low = min(coeff)
    if low >= 0:
        z = [i for i in range(10) if iszero(ray[i])]
        assert z == [i for i in range(10) if pol(*([ray[i]]*4)) == 0]
        assert all(pol(ray[i],ray[i],ray[j],ray[j])>0 for i,j in combinations(z,2))
        leaves[depth] += 1
        zeros[len(z)] += 1
        return
    assert depth < 5
    splits[depth] += 1
    q = v.quads[coeff.index(low)]
    a = q[0]
    b = next(i for i in q if i != a)
    s = register(tuple(x+y for x,y in zip(matrices[ray[a]],matrices[ray[b]])))
    for i in [a,b]:
        changed = ray[:]
        changed[i] = s
        recompute(changed,depth+1)

def traverse(chain, group):
    if chain[-1] == 65535:
        vals = [compare(*q) for q in cwr(chain,4)]
        recompute([ids[g] for g in chain],0,vals)
        return
    for g in v.up[chain[-1]]:
        if all(t[g]>=g for t in group):
            traverse(chain+[g],[t for t in group if t[g]==g])
traverse([v.root],v.actions)
assert compare.cache_info().misses == 714411
assert splits==v.splits and leaves==v.leaves and zeros==v.zero_counts
print('Sign-sum comparison', compare.cache_info())
print('Sign-sum table including split rays', pol.cache_info())
print('Independent leaves', sorted(leaves.items()))
print('Independent equality counts', sorted(zeros.items()))
print('Independent sign-sum check passed.')
