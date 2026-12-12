"""Audit the whole CSV and recompute selected digits by exact integer recurrences."""
import csv
from pathlib import Path
from digits import primes,coeffs,compute_B,digit

def main():
    if not __debug__: raise RuntimeError("Use assertions")
    path=Path(__file__).resolve().parents[1]/'evidence'/'screen.csv'
    bound=2**20
    with path.open() as src:
        rows=[tuple(map(int,row)) for row in list(csv.reader(src))[1:]]
    assert [p for p,_,_ in rows]==[p for p in primes(bound) if p>=5]
    assert all(n==p+4 and 0<=d<p for p,n,d in rows)
    zeros=[p for p,n,d in rows if not d]
    print(len(rows),"primes through",bound)
    print("zero digit primes",zeros)
    primeset=set(primes(bound+4))
    def earlier(n):
        return (n<=16 or n in primeset or
                (n-2 in primeset and n-2!=234781 and n-2<bound)
                or (n-1)//2 in primeset)
    outside=[n for p,n,d in rows if d and not earlier(n)]
    print(len(outside),"positive tests outside the specified comparison families")
    print("below 400", [n for n in outside if n<400])
    small=[(p,d) for p,n,d in rows if p<=2500]
    P=coeffs(2504)
    for p,d in small:
        assert digit(p,P)[1]==d
    print("all",len(small),"small digits through 2500 match")
    for p in zeros:
        b=compute_B(p+4,coeffs(p+4,p**3),p**3)
        assert b%(p**2)==0
        print(p,'B mod p^3 =',b,'B/p^2 mod p =',b//p**2)
    print("Auxiliary residues only. No congruence for AT modulo p^3 is assumed.")
    for pos in (9999,19999,39999,79999,-1):
        p,n,d=rows[pos]
        assert digit(p)[1]==d
        print("matched sample",p,d)
if __name__=='__main__':main()
