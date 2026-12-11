"""Finite cross-checks of the tables and examples printed in main.tex.

The expected entries are transcribed literals or formulas. The values for
comparison are obtained from legal play at heap zero, with full windows.
Run with python3 -E -B paper_checks.py. No external libraries required.
"""
from check import analyze, cycle, mex, spell


def base_table(limit):
    # Row order: first four rows then the lower four rows. The columns
    # give the long digit pairs, allowed short digits, and actual digit.
    rows = [
        ({"21"}, {1, 2}, 0), ({"13"}, {1}, 0),
        ({"30"}, {0}, 1), ({"02"}, {0, 2}, 1),
        ({"11"}, {1}, 0), ({"10"}, {0, 1, 3}, 2),
        ({"00", "02"}, {0}, 1), ({"01"}, {2}, 3)
    ]
    seen = [set() for _ in rows]
    for m in range(1, limit+1):
        b, c, L = 4*m+1, 4*m+2, 8*m+3
        q, w, _ = cycle((2,b,c))
        assert q == 0 and len(w) == L
        for x in range(L):
            j = 4*(x>=b) + x%4
            pair = spell([w[(x+b)%L],w[(x+c)%L]])
            pairs, shorts, center = rows[j]
            assert pair in pairs and center == w[x]
            for s in (-2,2):
                digit = w[(x+s)%L]
                seen[j].add(digit)
                assert digit in shorts
                assert mex([int(pair[0]),int(pair[1]),digit]) == center
    assert seen == [entry[1] for entry in rows]


def family_table(m, ell, w):
    M = 2*m+ell
    b,c,d = 4*m+1,4*m+2,4*(m+ell)-1
    assert spell(w) == '0011'*m + '0213'*ell + '2233'*m
    U = lambda q: int(q%M >= m)
    V = lambda q: int(q%M >= m+ell)
    for q in range(M):
        table = (
            (1+2*V(q), 2*U(q+m), 1+2*V(q+m), 1+2*U(q-m-1)),
            (1+2*U(q), 1+2*V(q+m), 1+2*U(q+m), 2*V(q-m)),
            (2*V(q+1), 1+2*U(q+m), 2*V(q+m+1), 2*U(q-m)),
            (2*U(q+1), 2*V(q+m+1), 2*U(q+m+1), 1+2*V(q-m))
        )
        for alpha, row in enumerate(table):
            assert tuple(w[(4*q+alpha+s)%len(w)] for s in (2,b,c,d)) == row


def construction(limit):
    n = 0
    for m in range(1,limit+1):
        b, c, L = 4*m+1, 4*m+2, 8*m+3
        W = '0011'*m + '0213'*m + '021'
        for k in range(3):
            for u in range(L):
                n += 1
                a = c+1+u
                d = a+k*L
                t,r = divmod(u,4)
                q,w,R,_,_,H,_ = analyze((2,b,c,d))
                assert q == 0
                if r == 2 or u == 8*m+1:
                    assert spell(w) == W and list(w) == R
                    continue
                v = c if r == 1 else b
                def pattern(i):
                    if r == 0: return '3223'
                    if r == 1: return '2233' if a+i < L else '2130'
                    return '1302' if a+i < 12*m+3 else '3322'
                T = ''.join(pattern(i)[i%4] for i in range(v))
                assert T[0]!='0' and T[-1]!='0' and '00' not in T
                assert spell(w) == (W*(k+2))[:d] + T
                assert L < a+v < 2*L
                if r:
                    assert list(w)==R
                    continue
                assert H == [k*L+4*j-1 for j in range(max(m,t+1),min(m+t,2*m)+1)]
                for x in H:
                    j=(x-k*L+1)//4
                    options=[w[(x+s)%len(w)] for s in (2,b,c,d)]
                    assert options == [2,2,2,1 if j>m else (2 if k else 3)]
                if u == 8*m:
                    assert (w[-2],R[-2]) == (3,2)
                    assert [w[(s-2)%len(w)] for s in (2,b,c,d)] == [0,1,0,1]
                if not k and t<m:
                    family_table(m,t+1,w)
    print(n, "games, phase choices, progression endpoints and successor tables passed")


def examples():
    q,w,R,A,B,H,E=analyze((2,5,6,7))
    assert q == 0 and spell(w) == "001102132233" and spell(R) == "001001132233"
    assert H == [3] and not E and (B.count(3),A.count(3)) == (1,0)
    for S,word in (
        ((2,5,6),"00110213021"), ((2,5,7),"0011021322031001122332"),
        ((2,6,7),"0011001120312"), ((5,6,7),"000001111122")
    ):
        q,w,_ = cycle(S)
        assert q == 0 and spell(w) == word
        assert all(mex(w[(x+s)%len(w)] for s in S)==g for x,g in enumerate(w))
    got=[analyze((2,5,6,d)) for d in range(7,18)]
    assert [len(row[1]) for row in got] == [12,14,11,15,16,18,11,19,20,11,11]
    assert [len(row[5]) for row in got] == [1,0,0,0,1,0,0,0,0,0,0]
    assert spell(got[1][1]) == "00110213223021"
    q,w,_,_,_,H,_=analyze((2,5,6,18))
    assert q == 0 and len(w)==23 and H==[14]
    q,w,R,A,B,H,E=analyze((5,11,12,14))
    assert (q,len(w),H,E,B.count(3),A.count(3))==(73,42,[12],[26],5,1)
    q,w,_,_,_,H,_=analyze((1,2,6,11))
    assert (q,spell(w),H)==(3,"012301201234",[9])
    print("Printed words, deletions, residue interval, mixed counts and outside tie passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    examples()
    base_table(12)
    construction(12)
