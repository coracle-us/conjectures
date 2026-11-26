"""Test the growth-rate content of Conjecture 9 (arXiv 2609.18522) for f >= 5:
in each residue class r of d mod 2f, the preperiod length is eventually linear in h with the stated
slope, or eventually quadratic with the stated leading coefficient (class r = f+2 splits by d mod 4f).
For each class, report the first h from which the stated pattern holds through the last computed d,
and flag classes where a pattern that held through d <= 250 breaks for 250 < d <= 500."""
import sys
from fractions import Fraction as Fr

def rule(f, r):
    q = (f+1)//2; s = r - (f+q)
    lin = {1: 2*f+1, 2: 2*f, f: 4*f+1, f+1: 2*f+3, 2*f-1: f, 2*f: f}
    if r in lin: return ('lin', lin[r])
    if 3 <= r <= f-1: return ('lin', f+1)
    if r == f+2: return ('quad2', 4*f+9)
    base = 9*f + (14 if f % 2 == 0 else 15)
    if s == 0: a = Fr(base, 4)
    elif s > 0: a = Fr(base + (2 if f % 2 == 0 else 0) - 2*s, 4)
    else: a = Fr(base + (2 if f % 2 == 0 else 0) + 2*s, 4)
    return ('quad', a)

def first_ok(seq, kind, c):
    """smallest index i such that the pattern holds on seq[i:]"""
    n = len(seq)
    if kind == 'lin':
        good = [seq[j+1]-seq[j] == c for j in range(n-1)]
        i = n-1
        while i > 0 and good[i-1]: i -= 1
        return i
    good = [seq[j+2]-2*seq[j+1]+seq[j] == 2*c for j in range(n-2)]
    i = n-2
    while i > 0 and good[i-1]: i -= 1
    return i

data = {}
for fn in sys.argv[1:]:
    for line in open(fn):
        t = line.split()
        if len(t) == 5: data[(int(t[0]), int(t[1]))] = int(t[2])
fs = sorted({f for f, _ in data if f >= 5})
issues = 0; checked = 0
for f in fs:
    for r in range(1, 2*f+1):
        kind, c = rule(f, r)
        subs = [(None, [d for d in range(r, 501, 2*f)])] if kind != 'quad2' else \
               [(par, [d for d in range(r + par*2*f, 501, 4*f)]) for par in (0, 1)]
        for par, ds in subs:
            if not all((f, d) in data for d in ds) or len(ds) < 5: continue
            seq = [data[(f, d)] for d in ds]; checked += 1
            ds250 = [d for d in ds if d <= 250]
            i_all = first_ok(seq, 'lin' if kind == 'lin' else 'quad', c)
            i_250 = first_ok(seq[:len(ds250)], 'lin' if kind == 'lin' else 'quad', c) if len(ds250) >= 5 else None
            tag = ''
            if i_250 is not None and i_250 <= len(ds250) - 3 and ds[i_all] > 250:
                tag = 'BREAKS AFTER 250'
            elif ds[i_all] > 250 or i_all >= len(ds) - 3:
                tag = 'no stable pattern'
            if tag:
                issues += 1
                print(f"f={f} r={r}{'' if par is None else ' parity '+str(par)} {kind} c={c}: pattern holds from d={ds[i_all]}; {tag}; values", seq)
print("classes checked:", checked, "flagged:", issues)
