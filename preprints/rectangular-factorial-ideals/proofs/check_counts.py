"""Independent finite checks of the exponents and complementary bound."""
from math import prod
from itertools import combinations
from collections import Counter


def compositions(r, m):
    for cuts in combinations(range(r + m), m):
        t = (-1,) + cuts + (r + m,)
        yield tuple(b - a - 1 for a, b in zip(t, t[1:]))


def factors(p, n):
    f = [2]
    while f[-1] * p <= n:
        f.append(f[-1] * p)
    return f


def direct(z, moduli):
    r, m = sum(z), len(z)-1
    nums = Counter()
    prefix = 0
    for j, a in enumerate(z[:-1]):
        prefix += a
        for h in range(prefix+j+1, r+j+1):
            nums[h] += 1
        for h in range(1, a+1):
            nums[h] += m-j
    return tuple(sum(c for h,c in nums.items() if h % d == 0) for d in moduli)


def capacity(p, r, m):
    v = 0
    for d in factors(p, r+m)[2:]:
        hooks = sum((m+j)//d - j//d for j in range(r))
        floor = sum(max(0, (m+j)//d - j) for j in range(r))
        assert hooks >= floor
        v += (2 if p == 2 else p-1) * (hooks-floor)
    assert v <= m-r < (r-p)*(m-p)


def formula(p, r, m):
    mods = factors(p, r+m)
    expected = {(r*r//4 + k*(m-r+k), r-p-k) + (0,)*(len(mods)-2)
                for k in range(r-p+1)}
    observed = set()
    total = 0
    for z in compositions(r,m):
        profile = direct(z, mods)
        assert any(all(a <= b for a,b in zip(t,profile)) for t in expected)
        observed.add(profile)
        total += 1
    assert expected <= observed
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    count = sum(formula(p,r,m) for p in (2,3,5,7)
                for r in range(p+1, min(2*p,9)) for m in range(r,9))
    cases = 0
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        for r in range(p+1,2*p):
            for m in range(r,201):
                capacity(p,r,m)
                cases += 1
    print("Weak compositions checked",count)
    print("Complementary exponent bounds checked",cases)
