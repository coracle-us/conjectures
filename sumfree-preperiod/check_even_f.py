"""Independent check (pure Python, separate from sumfree.c) of the even-f quadratic classes
with s < 0 in Definition 8 (h2) of arXiv 2609.18522.
Builds S_{f,f+d} greedily with a set of pair sums, finds the eventual period of the difference
sequence D from a long tail, and reports the preperiod k next to the printed K_r(h,f)."""
import sys
from fractions import Fraction as Fr

def preperiod(f, d, n):
    g = f + d
    S = [f, g]; sums = {f + g}
    x = g
    while len(S) < n:
        x += 1
        if x in sums: continue
        for t in S: sums.add(x + t)
        S.append(x)
    D = [S[i] - S[i-1] for i in range(1, n)]
    N = len(D); tail = N // 2
    for p in range(1, tail // 3):
        if all(D[i] == D[i+p] for i in range(N - tail, N - p)):
            break
    else:
        return None
    k = N - tail
    while k > 0 and D[k-1] == D[k-1+p]: k -= 1
    return k, p

def printed_h2(f, r, h):
    q = (f + 1) // 2; s = r - (f + q)
    assert f % 2 == 0 and s < 0
    return Fr(9*f+16+2*s, 4)*h*h + Fr(15*f+42+6*s, 4)*h + Fr(3*f+2+2*s, 2)

if __name__ == '__main__':
    for f, r in [(8, 11), (12, 15), (12, 17), (16, 21)]:
        rows = []
        for h in range(2, 9):
            d = r + 2*f*h
            pr = printed_h2(f, r, h)
            n = int(pr) * 3 + 4000
            res = preperiod(f, d, n)
            rows.append((h, d, res[0] if res else None, pr))
        print(f"f={f} r={r} (s={r-(f+(f+1)//2)}):")
        for h, d, k, pr in rows:
            print(f"   d={d:4d} h={h} computed k={k}  printed K={pr}")
        ks = [k for _, _, k, _ in rows]
        print("   second differences of computed k:", [ks[i+2]-2*ks[i+1]+ks[i] for i in range(len(ks)-2)],
              " printed leading coefficient x2 =", 2*Fr(9*f+16+2*(r-(f+(f+1)//2)), 4))
