"""Exact Gaussian rational arithmetic and a Hermitian PSD test."""
from dataclasses import dataclass
from fractions import Fraction as Q


def need(cond, why):
    if not cond:
        raise ArithmeticError(why)


def rational(x):
    if isinstance(x,(float,bool)):
        raise ValueError("Use rational entries")
    return Q(x)


@dataclass(frozen=True,slots=True)
class Z:
    a: Q
    b: Q=Q(0)
    def __post_init__(self):
        object.__setattr__(self,"a",rational(self.a))
        object.__setattr__(self,"b",rational(self.b))
    def __bool__(self):
        return bool(self.a or self.b)
    def __neg__(self):
        return Z(-self.a,-self.b)
    def __add__(self,y):
        y=coerce(y)
        return Z(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __sub__(self,y):
        return self+(-coerce(y))
    def __rsub__(self,y):
        return coerce(y)+(-self)
    def __mul__(self,y):
        y=coerce(y)
        return Z(self.a*y.a-self.b*y.b,self.b*y.a+self.a*y.b)
    __rmul__=__mul__
    def __truediv__(self,y):
        y=coerce(y)
        d=y.a*y.a+y.b*y.b
        return Z((self.a*y.a+self.b*y.b)/d,(self.b*y.a-self.a*y.b)/d)
    def star(self):
        return Z(self.a,-self.b)
    def real(self):
        need(not self.b,"expected real value")
        return self.a
    def out(self):
        return [str(self.a),str(self.b)] if self.b else str(self.a)


def coerce(x):
    if isinstance(x,Z):
        return x
    return Z(*x) if isinstance(x,(list,tuple)) and len(x)==2 else Z(x)


def table(n,fn):
    return [[coerce(fn(i,j)) for j in range(n)] for i in range(n)]


def psd(A):
    n=len(A)
    if any(A[i][j]!=A[j][i].star() for i in range(n) for j in range(i+1)):
        raise ValueError("Non-Hermitian input")
    B=[list(r) for r in A]
    rank=0
    for i in range(n):
        d=B[i][i].real()
        if d<0 or (d==0 and any(B[i][i:])):
            return -1
        if not d:
            continue
        rank+=1
        for j in range(i+1,n):
            if B[j][i]:
                factor=B[j][i]/d
                for k in range(i+1,n):
                    B[j][k]-=factor*B[i][k]
    return rank
