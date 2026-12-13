"""Independent specialization at v=2 over the rationals, Python 3.9+.

Check all contextual relations with row and column multisets 11234, every
trace using exact elimination, and the leading determinant times x[1,1].
All other margins and lengths are killed by projection.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product

v = Q(2)
delta = v - 1 / v
margin = (1, 1, 2, 3, 4)
weights = {(1, 1, 2, 4, 3): -(1+v), (1, 1, 3, 4, 2): -v*(1+v),
           (1, 2, 1, 3, 4): Q(1), (1, 2, 1, 4, 3): Q(1)}

def check(test, what):
    if not test:
        raise ValueError(what)

def flip(a, i):
    return a[:i] + (a[i+1], a[i]) + a[i+2:]

def inv(w):
    return sum(x > y for i, x in enumerate(w) for y in w[i+1:])

@lru_cache(None)
def evaluate(a, b):
    for i in range(4):
        p, q = (a[i], b[i]), (a[i+1], b[i+1])
        if p <= q:
            continue
        A, B = flip(a, i), flip(b, i)
        if a[i] == a[i+1] or b[i] == b[i+1]:
            return v * evaluate(A, B)
        if b[i] < b[i+1]:
            return evaluate(A, B)
        return evaluate(A, B) + delta * evaluate(A, b)
    return weights.get(b, Q(0)) if a == margin else Q(0)

def contexts():
    count = 0
    words = sorted(set(permutations(margin)))
    for a, b in product(words, repeat=2):
        for i in range(4):
            A, B = flip(a, i), flip(b, i)
            if a > A or b > B or (a == A and b == B):
                continue
            if a == A or b == B:
                check(evaluate(A,B) == v*evaluate(a,b), "equal index")
                count += 1
            else:
                check(evaluate(A,b) == evaluate(a,B), "commuting pair")
                check(evaluate(A,B) == evaluate(a,b)+delta*evaluate(a,B), "crossing")
                count += 2
    return count

def reduce_row(row, basis):
    while row:
        pivot = min(row)
        if pivot not in basis:
            return {j: x/row[pivot] for j,x in row.items()}
        factor = row[pivot]
        for j,x in basis[pivot].items():
            row[j] = row.get(j, Q(0)) - factor*x
            if not row[j]:
                del row[j]
    return {}

def trace_check(n):
    group = list(permutations(range(n)))
    basis = {}
    for w in group:
        for i in range(n-1):
            left = tuple(i if j==i+1 else i+1 if j==i else j for j in w)
            right = flip(w, i)
            row = {}
            for t,x in [(left,Q(1)),(right,Q(-1)),
                        (w,delta*((inv(left)<inv(w))-(inv(right)<inv(w))))]:
                row[t] = row.get(t,Q(0))+x
            row = reduce_row({t:x for t,x in row.items() if x},basis)
            if row:
                basis[min(row)] = row
    if n == 3:
        check(any(sum(x*(-1)**inv(w) for w,x in row.items())
                  for row in basis.values()), "classical sign would be a trace")
    else:
        profile = {w:evaluate(margin,tuple(margin[j] for j in w)) for w in group}
        residual = reduce_row({w:x for w,x in profile.items() if x},basis)
        check(not residual,"separating form is nonzero on a trace")
    return len(group)-len(basis)

if __name__ == "__main__":
    print("Degree 3 trace-space dimension",trace_check(3), "and sign excluded")
    print("Degree 5 contextual relations",contexts())
    print("Degree 5 trace-space dimension",trace_check(5), "and trace test zero")
    target = sum((-1/v)**inv(w)*evaluate((1,2,3,4,1),w+(1,))
                 for w in permutations(range(1,5)))
    check(target == (1-v)/v**2,"target mismatch")
    print("Degree 5 target",target)
