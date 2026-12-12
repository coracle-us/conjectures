"""Finite table for the four local arguments. The proofs are in the draft.
No external dependencies. Run python3 -B experiments/fifteen.py."""
from functools import lru_cache
from recur import best, f, mu, necessary, primes, rising, stable, threshold

def arms(r, n, floor=0):
    if n == 0:
        if r == 0:
            yield ()
        return
    for i in range(floor, r//n+1):
        for a in arms(r-i,n-1,i):
            yield (i,)+a

def run():
    d = {}
    updates = []
    tested = 0
    for r in range(1,16):
        for p in primes(15):
            for m in range(1,threshold(15,2)+1):
                n = m-1
                def old(q,j):
                    return d[p,q,j] if j and q else 0
                def R(q,k):
                    return rising(q,k,p)
                w = old(r,n)
                full = old(r-1,m)+R(r,m)
                vals = [mu(r,k,p)+max(w,old(r-1,n)+R(r,k)) for k in range(1,m)]
                low = min(vals+[full])
                if m >= threshold(r,p):
                    top = stable(r,p)
                    assert top <= low
                else:
                    top,_ = best(r,m,p)
                assert low <= top
                tested += 1
                if low < top:
                    assert full >= top and top == low+1
                    save = top-w
                    A = [a for a in arms(r,n) if sum(f(x,p) for x in a)<save]
                    assert all(sum(f(x,p) for x in a)==save-1 for a in A)
                    key = p,r,m
                    updates.append(key)
                    if key == (3,14,8):
                        assert A == [(2,)*7]
                        y = R(14,7)+R(13,7)+old(12,7)
                    elif key == (2,15,6):
                        assert A == [(3,)*5]
                        y = R(15,5)+R(14,5)+R(13,5)+old(12,5)
                    elif key == (2,15,7):
                        assert A == [(0,3,3,3,3,3),(1,2,3,3,3,3)]
                        y = R(15,5)+min(1+old(14,6), R(14,5)+R(13,5)+1+old(12,6))
                    elif key == (3,15,7):
                        assert A == [(2,2,2,2,2,5)]
                        y = R(15,6)+R(14,6)+old(13,6)
                    else:
                        raise AssertionError(key)
                    assert y+save-1 >= top
                    print(key,"lower",low,"upper",top,"interior",full,
                          "arm cost",save-1,"residual",y,"arms",A)
                d[p,r,m] = top
    assert len(updates)==4
    print(tested,"width-degree-prime triples verified with the four local arguments")
    print("Degree 14, prime 3", [d[3,14,m] for m in range(1,10)])
    print("Degree 15, prime 2", [d[2,15,m] for m in range(1,26)])
    print("Degree 15, prime 3", [d[3,15,m] for m in range(1,13)])

if __name__ == "__main__":
    run()
