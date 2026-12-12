"""Exact finite checks of R_n(3/2) using Pauli words, independent of the paper's code.

Positive definiteness under a partial transpose does not certify separability.
This script does not check the pair-specific decompositions or uniqueness.
"""
from itertools import product

def positive(a):
    # Symmetric fraction-free elimination. Check the signs of all leading minors.
    previous = 1
    for j, row in enumerate(a):
        pivot = row[j]
        if pivot <= 0:
            raise ValueError((j, pivot))
        for k in range(j + 1, len(a)):
            r = a[k]
            for i in range(k, len(a)):
                quotient, rem = divmod(r[i]*pivot - row[k]*row[i], previous)
                if rem:
                    raise ArithmeticError
                r[i] = quotient
        previous = pivot

def terms(n):
    # Each factor equals i^phase X^u Z^v. A Z to the left of an X flips sign.
    for w in product(((1,0,0),(1,1,1),(0,1,0)),repeat=n):
        u = v = phase = x = z = 0
        for i,(a,b,c) in enumerate(w):
            x |= a << i
            z |= b << i
            phase += c + 2*v*a
            u ^= a
            v ^= b
        if u or v:
            continue
        sign = (phase - n%2) % 4
        if sign not in (0,2):
            raise ArithmeticError
        yield x,z,sign+(x&z).bit_count()

def verify(n):
    d = 2**n
    words = list(terms(n))
    N = (3**n + 3*(-1)**n)//4
    if len(words)!=N:
        raise ValueError('wrong trace support')
    # One representative of every cut and its complement, including the identity.
    for mask in range(d//2):
        a = [[0]*d for _ in range(d)]
        for x,z,phase in words:
            sign = 3*(-1)**((phase//2 + (mask&x&z).bit_count())%2)
            for i in range(d):
                a[i^x][i] += -sign if (i&z).bit_count()%2 else sign
        if mask==0:
            if sum(t*t for row in a for t in row)!=9*d*N:
                raise ValueError('witness trace')
            for i in range(n):
                bit=1<<i
                for j in range(d):
                    for k in range(d):
                        if not (j|k)&bit and a[j][k]+a[j+bit][k+bit]!=0:
                            raise ValueError('nonuniform marginal')
        # Even n has real coefficients. Odd n has i times a real skew matrix.
        if n%2:
            a = [[0]*d+[-t for t in row] for row in a]+[row+[0]*d for row in a]
        for j in range(len(a)):
            a[j][j]+=2*N
            if any(a[j][k]!=a[k][j] for k in range(j)):
                raise ValueError('asymmetric')
        positive(a)
    print(f'n={n}, words={N}, state positive definite, {d//2-1} cuts strictly PPT, {n} one-site traces uniform, witness 3/2')

if __name__=='__main__':
    for size in range(3,7):
        verify(size)
