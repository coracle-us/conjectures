"""Exact independent check of IV. A bit is set for a zero, bit i for index i.
Every ordered shift quadruple that can satisfy the premises is evaluated.
There is no anchoring and no assumption that p is the least period.
"""
from itertools import product


def verify(p, zero, shifts):
    z = [(zero >> i) & 1 for i in range(p)]
    a = [sum(z[(i+s)%p] for s in shifts) for i in range(p)]
    b = [sum(z[(i-s)%p] for s in shifts) for i in range(p)]
    assert all((b[i]==0) == bool(z[i]) for i in range(p))
    assert all(not z[i] or a[i]==0 for i in range(p))
    assert all(b[i]!=4 or a[i]==4 for i in range(p))
    h = sum(a[i]==0 and not z[i] for i in range(p))
    e = sum(a[i]==4 and b[i]!=4 for i in range(p))
    assert b.count(3)-a.count(3)==h+3*e
    assert (b.count(3)==a.count(3)) == all((a[i]==0) == bool(z[i]) for i in range(p))
    return h, e, b.count(3), a.count(3)


def circles(p):
    count = repeats = bad = excess = 0
    mask = (1<<p)-1
    for z in range(1<<p):
        # If Z has 4 or fewer translates covering its complement,
        # 5 |Z| >= p. Each translate must be disjoint from Z.
        if 5*bin(z).count("1") < p: continue
        plus = [((z<<s)|(z>>(p-s))) & mask for s in range(p)]
        choices = [s for s in range(p) if not z & plus[s]]
        cover = z
        for s in choices: cover |= plus[s]
        if cover != mask: continue
        for q in product(choices,repeat=4):
            i,j,k,l = q
            if z | plus[i] | plus[j] | plus[k] | plus[l] != mask: continue
            h,e,b3,a3 = verify(p,z,q)
            if h and not bad:
                print('example',p, 'zeros', [i for i in range(p) if (z >> i)&1],
                      'shifts',q,'h e B3 A3',h,e,b3,a3)
            count += 1
            repeats += len(set(q)) < 4
            bad += h>0
            excess += e>0
    return count,repeats,bad,excess


if __name__ == "__main__":
    if not __debug__: raise SystemExit("This check needs assertions.")
    total = [0]*4
    print("p admissible repeated_shifts h_positive e_positive")
    for p in range(1,15):
        stats = circles(p)
        print(p,*stats,flush=True)
        total = [x+y for x,y in zip(total,stats)]
        if p==7: assert total[0]==3934
    print("p<=14 totals",*total)
    # A larger witness with both terms nonzero. Each nonzero letter
    # is treated as a 1. Source is the original package's checked control.
    digits = "112120232310200013111044321222003301100103"
    z = sum(1<<i for i,v in enumerate(digits) if v=="0")
    s = (5,11,12,14)
    result = verify(len(digits),z,s)
    print("additional control",s, "period",len(digits),"h e B3 A3",*result)
    assert result == (1,1,5,1)
