"""Independent check for OOOOOOB Version C (arXiv 2605.23213, Conj 3.1).
Different representation from search.c: a position is a sorted tuple of pile sizes.
Move: take 1 token from one pile, or 1 token from each of two different piles."""
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)

def options(pos):
    p = list(pos); out = set(); k = len(p)
    for i in range(k):
        q = p[:]; q[i] -= 1
        out.add(tuple(sorted(x for x in q if x)))
        for j in range(i+1, k):
            r = q[:]; r[j] -= 1
            out.add(tuple(sorted(x for x in r if x)))
    return out

@lru_cache(maxsize=None)
def is_P(pos):
    return all(not is_P(o) for o in options(pos))

def from_counts(c):  # c[0] = number of 1s, c[1] = number of 2s, ...
    return tuple(sorted(s for s, a in enumerate(c, 1) for _ in range(a)))

if __name__ == "__main__":
    # sanity checks against the paper's own lemmas
    assert is_P((1,1,1)) and is_P((2,2,2)) and not is_P((1,1,2))          # Lemma 3.1, 3 piles
    assert is_P(from_counts([0,1,3])) and is_P(from_counts([1,0,2]))      # Lemma 3.3 sporadic P
    assert not is_P(from_counts([2,2,3])) and (1*2+2*2+3*3) % 3 == 0       # the stated exception
    for c in [[2,2,2,2,2,2,3], [2,2,2,2,2,2,4], [2,2,2,2,2,2,2,2]]:
        pos = from_counts(c); t = sum(pos)
        actual = 'P' if is_P(pos) else 'N'; pred = 'P' if t % 3 == 0 else 'N'
        # certificate: for N, a P option; for P, all options N
        cert = next((o for o in options(pos) if is_P(o)), None)
        print(c, "tokens", t, "actual", actual, "predicted", pred,
              "| P-option:" if cert else "| no P-option", cert if cert else "")
