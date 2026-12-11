#!/usr/bin/env python3
"""Full Grundy replay. Standard library, Python 3.9 or newer, integer arithmetic only."""
import argparse
import math
from collections import Counter
from itertools import combinations


def mex(values):
    values = set(values)
    k = 0
    while k in values:
        k += 1
    return k


def cycle(moves):
    """First repeat of the complete length-max(moves) window. No truncation."""
    d = moves[-1]
    g, seen = bytearray(), {}
    while True:
        x = len(g)
        if x >= d:
            state = bytes(g[x-d:x])
            if state in seen:
                q = seen[state]
                p = x-d-q
                assert p > 0 and g[q:q+d] == g[q+p:q+p+d]
                # Once all moves are legal the next value is determined by that window.
                return q, bytes(g[q:q+p]), bytes(g)
            seen[state] = x-d
        g.append(mex(g[x-u] for u in moves if u <= x))


def spell(seq):
    return ''.join(map(str, seq))


def analyze(moves):
    q, word, actual = cycle(moves)
    p = len(word)
    A, B, H, E, R = [], [], [], [], []
    for i, v in enumerate(word):
        back = [word[(i-u) % p] for u in moves]
        ahead = [word[(i+u) % p] for u in moves]
        assert mex(back) == v                # Verify the cyclic forward rule.
        assert ahead == [actual[q+i+u] for u in moves]
        assert (word[(i+moves[0]) % p] == 1) == (v == 0)
        A.append(ahead.count(0))
        B.append(back.count(0))
        R.append(mex(ahead))
        assert v not in ahead and R[-1] <= v
        assert not (B[-1] == 4 and A[-1] != 4)
        if v and not R[-1]:
            H.append(i)
        if A[-1] == 4 and B[-1] != 4:
            E.append(i)
    assert B.count(3) - A.count(3) == len(H) + 3*len(E)
    assert (B.count(3) == A.count(3)) == (not H)
    return q, word, R, A, B, H, E


def validate_family(limit):
    cases = 0
    for m in range(1, limit+1):
        base = (2, 4*m+1, 4*m+2)
        q, w, _ = cycle(base)
        assert q == 0 and spell(w) == '0011'*m + '0213'*m + '021'
        assert all(v == mex(w[(x+s) % len(w)] for s in base) for x, v in enumerate(w))
        for t in range(1, m+1):
            S = base + (4*(m+t)-1,)
            q, w, R, A, B, H, E = analyze(S)
            assert q == 0 and spell(w) == '0011'*m + '0213'*t + '2233'*m
            assert not E and max(A) < 4 and max(B) < 4
            expected = list(w)
            for j in range(m, m+t):
                expected[4*j-1] = 0
                expected[4*j+1] = 1
            assert R == expected and H == [4*j-1 for j in range(m, m+t)]
            cases += 1
    print(f'family through m={limit}, triples={limit}, quadruples={cases}: PASS')


def prediction(m, d):
    """Proposed word and reverse errors on the displayed period.
    This function is used only *after* replaying the game by the direct recurrence.
    """
    b, c, L = 4*m+1, 4*m+2, 8*m+3
    u = (d-c-1) % L
    r = c+1+u
    base = '0011'*m + '0213'*m + '021'
    if u % 4 == 2 or u == 8*m+1:
        return base, {}
    v = c if u % 4 == 1 else b
    def digit(i):
        if u % 4 == 0:
            code = '3223'
        elif u % 4 == 1:
            code = '2233' if r+i < L else '2130'
        else:
            code = '1302' if r+i < 12*m+3 else '3322'
        return code[i % 4]
    prefix = (base*((d+L-1)//L))[:d]
    errors = {}
    if u % 4 == 0:
        for j in range(max(4*m-1, u+3), min(8*m-1,r-4)+1,4):
            errors[d-r+j] = 0
            errors[d-r+j+2] = 1
        if u > 4*m:
            errors[d+b-2] = 2
    return prefix + ''.join(digit(i) for i in range(v)), errors


def validate_extensions(limit):
    kinds = Counter()
    print('extension sweep m=1, first L residues (u,d,q,p,kind)')
    for m in range(1, limit+1):
        b, c, L = 4*m+1, 4*m+2, 8*m+3
        for d in range(c+1, c+1+4*L):
            q, w, R, A, B, H, E = analyze((2,b,c,d))
            u = (d-c-1) % L
            redundant = u % 4 == 2 or u == 8*m+1
            p = L if redundant else d + (c if u % 4 == 1 else b)
            assert q == 0 and p == len(w), (m,d)
            zeros = bytes(int(v == 0) for v in w)
            assert (zeros+zeros).index(zeros,1) == p, (m,d)
            assert (spell(w) == '0011'*m + '0213'*m + '021') == redundant, (m,d)
            h = min(u//4+1,2*m-u//4) if u % 4 == 0 else 0
            assert len(H) == h and 12*h <= p and ((12*h == p) == (d+1 == 8*m)), (m,d)
            assert (R == list(w)) == (u % 4 != 0), (m,d)
            assert (not H) == (u % 4 != 0 or u == 8*m), (m,d)
            word, errors = prediction(m,d)
            assert word == spell(w), (m,d)
            actual = {i: R[i % len(w)] for i in range(p)
                      if R[i % len(w)] != w[i % len(w)]}
            assert actual == errors, (m,d,actual,errors)
            kind = 'full' if R == list(w) else ('zeros only' if not H else 'zero failure')
            kinds[kind] += 1
            if m == 1 and d < c+1+L:
                print(u,d,q,len(w),kind)
    print('all four consecutive residue blocks per m through m=',limit,
          'cases=',sum(kinds.values()),dict(kinds),'PASS')


def display(S):
    q, w, R, A, B, H, E = analyze(S)
    p = len(w)
    print('S=', S, 'q=', q, 'p=', p, 'cycle starts at q; index columns from 0')
    for label, row in [('g',w), ('R',R), ('A',A), ('B',B)]:
        print(label, spell(row))
    print('H=', H, 'E=', E, 'B3=', B.count(3), 'A3=', A.count(3))
    print('T-=', [i for i,v in enumerate(B) if v == 4],
          'T+=', [i for i,v in enumerate(A) if v == 4])
    for x in H:
        print('heap',q+x,'value', w[x], 'successors', [w[(x+s)%p] for s in S])


def census(bound):
    totals, first, drops = Counter(), {}, set()
    best_h, best_p, ties = 0, 1, []
    for d in range(4, bound+1):
        for abc in combinations(range(1, d), 3):
            S = abc+(d,)
            if math.gcd(*S) != 1:
                continue
            q, w, R, A, B, H, E = analyze(S)
            p, h = len(w), len(H)
            drops.update((v,r) for v,r in zip(w,R) if v != r)
            flags = {'primitive':True, 'h>0':bool(H), 'e>0':bool(E),
                     'h>0 & e=0':bool(H) and not E, 'h>0 & q=0':bool(H) and q==0,
                     'full failure without h':not H and list(w)!=R}
            for label, yes in flags.items():
                if yes:
                    totals[label] += 1
                    first.setdefault(label, S)
            if h*best_p > p*best_h:
                best_h, best_p, ties = h, p, []
            if h*best_p == p*best_h:
                ties.append(S)
            if d <= 7:
                assert bool(H) == (S == (2,5,6,7))
    print(f'd<={bound} in order (d,a,b,c), anchored full Grundy cycles')
    for name in totals:
        print(name, totals[name], 'first', first[name])
    print('distinct (g,R) disagreements=', sorted(drops))
    print(f'max h/p={best_h}/{best_p}', 'attained by', ties)
    if bound == 29:
        assert (totals['primitive'],totals['h>0'],totals['e>0']) == (22619,960,69)


def controls():
    # Three-move boundary control for comparison with Preprint 13.
    q, w, g = cycle((1,4,10))
    assert (q,len(w)) == (16,11)
    opts = [g[11],g[14],g[20]]
    assert g[10] == 3 and opts == [2,1,2] and mex(opts) == 0
    print('preprint 13 control S=(1,4,10):', spell(g[:q]), '|', spell(w), 'options at 10:', opts)
    q, w, g = cycle((2,5,6,7))
    assert (q, len(w)) == (0,12) and g[:7] == g[12:19]
    print('hand check, heaps 0..18:', spell(g[:19]))
    for S in combinations((2,5,6,7),3):
        q, w, _ = cycle(S)
        assert q == 0 and all(v == mex(w[(x+s)%len(w)] for s in S) for x,v in enumerate(w))
        print('reversible deletion',S,'period',len(w),spell(w))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O. Assertions are part of the checks.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--bound', type=int, default=29)
    parser.add_argument('--family', type=int, default=24)
    parser.add_argument('--extensions', type=int, default=18)
    args = parser.parse_args()
    if args.bound < 7 or args.family < 1 or args.extensions < 1:
        parser.error('Use --bound >= 7 and --family >= 1 and --extensions >= 1')
    controls()
    for S in [(2,5,6,7),(1,2,4,6),(5,11,12,14)]:
        display(S)
    validate_family(args.family)
    validate_extensions(args.extensions)
    census(args.bound)
    print('All checks passed.')
