"""Order four, D = 16 per(X) - r sigma_3(X).
Standalone direct verifier. Run with python3 verify_flags.py.
All arithmetic uses Python integers. No input files or third-party packages.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as cwr, permutations
from operator import mul

if not __debug__:
    raise RuntimeError("Run without -O so all checks are active.")

I = range(4)
perms = list(permutations(I))
edges = [tuple(4*i+p[i] for i in I) for p in perms]
masks = [sum(1 << e for e in E) for E in edges]

def D(X):
    r = sum(X[:4])
    value = 0
    for i, j, k, l in edges:
        a, b, c, d = X[i], X[j], X[k], X[l]
        # Deleting each factor once gives sigma_3 when summed over permutations.
        value += 16*a*b*c*d - r*((a+b)*c*d + a*b*(c+d))
    return value


# Each 2-row/2-column submatrix is represented by its four positions.
blocks = [(4*i+k,4*i+l,4*j+k,4*j+l)
          for i,j in combinations(I,2) for k,l in combinations(I,2)]
@lru_cache(None)
def pair(f, g):
    X,Y = rays[f],rays[g]
    r,s = sum(X[:4]),sum(Y[:4])
    A,B = [],[]
    for i,j,k,l in blocks:
        # All four ways to assign the two labelled matrices to a matching.
        p = X[i]*Y[l]+X[l]*Y[i]+X[j]*Y[k]+X[k]*Y[j]
        h = s*(X[i]+X[j]+X[k]+X[l]) + r*(Y[i]+Y[j]+Y[k]+Y[l])
        A.append(p)
        B.append(8*p-h)
    return A,B

@lru_cache(None)
def polar(a,b,c,d):
    # Complementary row and column pairs occur in reverse order.
    X,U = pair(a,b)
    Y,V = pair(c,d)
    return sum(map(mul,X,reversed(V))) + sum(map(mul,U,reversed(Y)))

# Generate every support independently by testing all nonempty masks.
rays = {}
for f in range(1, 1 << 16):
    support, ray = 0, [0]*16
    for m, E in zip(masks, edges):
        if (m & f) == m:
            support |= m
            for e in E:
                ray[e] += 1
    if support == f:
        rays[f] = ray
assert len(rays) == 7443
# A cycle pair has exactly two supported permutations and eight edges.
# Check the cycle type separately and all zero directions explicitly.
zero = set()
for p, q in combinations(range(24), 2):
    a, b = perms[p], perms[q]
    h = [a.index(b[i]) for i in I]
    if len({0, h[0], h[h[0]], h[h[h[0]]]}) == 4:
        f = masks[p] | masks[q]
        assert f not in zero and rays[f] == [int(e in edges[p])+int(e in edges[q]) for e in range(16)]
        zero.add(f)
top = 65535
assert len(zero) == 72
zero.add(top)
assert all(v == 6 for v in rays[top])
values = {f:D(x) for f,x in rays.items()}
assert all(v >= 0 and (v == 0) == (f in zero) for f,v in values.items())

# Every minimal strict extension occurs by adjoining one new matching.
up, height, paths = {}, {}, {}
for f in sorted(rays, reverse=True):
    ext = {f | m for m in masks if (m & f) != m}
    up[f] = sorted(g for g in ext if all(h == g or h & g != h for h in ext))
    height[f] = 0 if f == top else 1 + max(height[g] for g in up[f])
    assert all(height[g]+1 == height[f] for g in up[f])
    paths[f] = 1 if f == top else sum(paths[g] for g in up[f])
assert all(height[m] == 9 for m in masks)
assert all(paths[m] == paths[masks[0]] for m in masks)
total = sum(paths[m] for m in masks)
print('Faces by dimension', sorted(Counter(9-h for h in height.values()).items()))
print('All flags', total, 'starting at I', paths[masks[0]])

# The group fixing I consists of simultaneous relabellings, with optional transpose.
root = masks[0]
def image(f, p, t):
    return sum(1 << (4*p[j if t else i]+p[i if t else j])
               for i in I for j in I if f & (1 << (4*i+j)))
actions = [{f:image(f,p,t) for f in rays if (f & root) == root}
           for p in perms for t in (0,1)]

# A second orbit check. Rank flags lexicographically by subtree sizes.
# Each sibling subtree occupies its own consecutive interval of ranks.
offset = {}
for f, children in up.items():
    start = 0
    for g in children:
        offset[f,g] = start
        start += paths[g]
    assert f == top or start == paths[f]
seen = bytearray(paths[root])

def mark_orbit(chain):
    for act in actions:
        rank = 0
        previous = root
        for g in chain[1:]:
            current = act[g]
            rank += offset[previous,current]
            previous = current
        assert not seen[rank]
        seen[rank] = 1

quads = list(cwr(range(10), 4))
index = {q:k for k,q in enumerate(quads)}
diag = [index[(i,)*4] for i in range(10)]
@lru_cache(None)
def expansion(i, j):
    # If generator i becomes i+j, every slot equal to i branches independently.
    rows = []
    for k, q in enumerate(quads):
        if i in q:
            terms = [()]
            for t in q:
                terms = [v+(u,) for v in terms for u in ((i,j) if t == i else (t,))]
            rows.append((k, [index[tuple(sorted(v))] for v in terms]))
    return rows

leaves, splits, zero_counts = Counter(), Counter(), Counter()
min_pair, min_positive, negatives = [], [], Counter()
def check(w, original, depth):
    assert depth <= 5
    low = min(w)
    if low >= 0:
        leaves[depth] += 1
        z = tuple(i for i in range(10) if w[diag[i]] == 0)
        assert z == original  # All zero rays are unchanged original generators.
        zero_counts[len(z)] += 1
        for i,j in combinations(z, 2):
            v = w[index[i,i,j,j]]
            assert v > 0
            min_pair.append(v)
        min_positive.append(min(x for x in w if x))
        return
    q = quads[w.index(low)]  # Ordered by lexicographic index tuple.
    assert len(set(q)) >= 2
    i, j = sorted(set(q))[:2]
    negatives[low] += 1
    splits[depth] += 1
    for a,b in ((i,j), (j,i)):
        child = w.copy()
        for k, cols in expansion(a,b):
            child[k] = sum(w[u] for u in cols)
        check(child, tuple(t for t in original if t != a), depth+1)

orbits = Counter()
def visit(chain, group):
    f = chain[-1]
    if f == top:
        assert len(chain) == 10 and len(group) == 1
        mark_orbit(chain)
        orbits[len(group)] += 1
        w = [polar(*q) for q in cwr(chain,4)]
        assert all(w[diag[i]] == 24*values[g] for i,g in enumerate(chain))
        check(w, tuple(i for i,g in enumerate(chain) if g in zero), 0)
        return
    for g in up[f]:
        if g == min(a[g] for a in group):
            visit(chain+[g], [a for a in group if a[g] == g])

visit([root], actions)
assert all(seen)
assert sum(24*48//k*n for k,n in orbits.items()) == total
assert sum(leaves.values()) == sum(orbits.values()) + sum(splits.values())
assert sum(leaves.values()) == 45000
assert len(quads) == 715 and polar.cache_info().misses == 714411
assert zero_counts == {1:36192, 2:8808}
assert min(min_pair) == 4608 and min(min_positive) == 4
print('Distinct identity flags marked', sum(seen))
print('Representative flags', sum(orbits.values()), 'polar cache', polar.cache_info())
print('Pair cache', pair.cache_info())
print('Splits by depth', sorted(splits.items()), 'total', sum(splits.values()))
print('Leaves by depth', sorted(leaves.items()), 'total', sum(leaves.values()))
print('Zero rays per leaf', sorted(zero_counts.items()), 'minimum mixed 2+2', min(min_pair))
print('Least positive leaf entry', min(min_positive), 'worst split entry', min(negatives))
print('Exact verification passed')
