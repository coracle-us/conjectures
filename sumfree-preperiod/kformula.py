"""Definition 8 of arXiv 2609.18522 (conjectured preperiod length K_r(h,f)), transcribed as printed,
for f >= 5. d = r + h*2f with 1 <= r <= 2f. Fractions kept exact."""
from fractions import Fraction as Fr

def K_printed(d, f):
    assert f >= 5
    r = (d - 1) % (2*f) + 1; h = (d - r) // (2*f)
    q = (f + 1) // 2; s = r - (f + q)
    if r == 1: K = (2*f+1)*h + (2*f+7)
    elif r == 2: K = 2*f*h + (2*f+7)
    elif 3 <= r <= f-1: K = (f+1)*h + (3*f+1+r)
    elif r == f: K = (4*f+1)*h + (5*f-3)
    elif r == f+1: K = (2*f+3)*h + (2*f+7)
    elif r == 2*f-1: K = f*h + (2*f+1)
    elif r == 2*f: K = f*h + (f+2)
    elif r == f+2:
        K = (4*f+9)*h*h + (4*f+9)*h - (0 if d % (4*f) == (f+2) % (4*f) else 1)
    elif f % 2 == 0:
        if s == 0: K = Fr(9*f+14,4)*h*h + Fr(15*f+42,4)*h + Fr(3*f+2,2)
        elif s > 0: K = Fr(9*f+16-2*s,4)*h*h + Fr(15*f+40+10*s,4)*h + Fr(3*f+2*s,2)
        else: K = Fr(9*f+16+2*s,4)*h*h + Fr(15*f+42+6*s,4)*h + Fr(3*f+2+2*s,2)
    else:
        if s == 0: K = Fr(9*f+15,4)*h*h + Fr(15*f+45,4)*h + Fr(3*f-1,2)
        elif s > 0: K = Fr(9*f+15-2*s,4)*h*h + Fr(15*f+45+10*s,4)*h + Fr(3*f+1+2*s,2)
        else: K = Fr(9*f+15+2*s,4)*h*h + Fr(15*f+45+6*s,4)*h + Fr(3*f+3+2*s,2)
    # corrections (k)
    if h == 0: K -= 2*f + r
    if h == 1: K -= 3*f + r
    if r == 1 and h == 0: K += f - 5
    if r == 1 and h == 1: K -= 5
    if r == 1 and h == 2: K -= 4*f + 7
    if r == 2 and h == 0: K += f - 4
    if r == 2 and h == 1: K -= 3
    if r == 3 and h == 2: K += 4*f + 1
    return K

if __name__ == "__main__":
    import sys
    data = {}
    for line in open(sys.argv[1]):
        t = line.split()
        if len(t) == 5: data[(int(t[0]), int(t[1]))] = int(t[2])
    from collections import defaultdict
    bad = defaultdict(list)
    for (f, d), k in sorted(data.items()):
        if f < 5: continue
        r = (d-1) % (2*f) + 1
        if K_printed(d, f) != k: bad[(f, r)].append((d, k, K_printed(d, f)))
    for key in sorted(bad): print(key, bad[key][:4], "... count", len(bad[key]))
